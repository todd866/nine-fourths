-- SPDX-License-Identifier: Apache-2.0
-- Adapted to the local tensor and price definitions.
import Unification.OmegaNetworks.PriceEfficient
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Logic.Equiv.Fin.Basic

section
/-! # Ripple-carry addition of addresses modulo `2^n` -/

namespace Unification.OmegaNetworks.Compression.Coloring

private abbrev args (n : ℕ) := Wire.pair .bit (.pair (word n) (word n))
private abbrev two := Wire.pair .bit .bit

private def full (x : Val (.pair .bit two)) : Val two :=
  let k := x.1.toNat + x.2.1.toNat + x.2.2.toNat
  (decide (k % 2 = 1), decide (2 ≤ k))

private theorem full_sum (b p q : Bool) :
    b.toNat + p.toNat + q.toNat = (full (b, p, q)).1.toNat + 2 * (full (b, p, q)).2.toNat := by
  cases b <;> cases p <;> cases q <;> decide

private def addBits : (n : ℕ) → Val (args n) → Val (word n)
  | 0, _ => ()
  | n + 1, x =>
    let z := full (x.1, x.2.1.1, x.2.2.1)
    (z.1, addBits n (z.2, x.2.1.2, x.2.2.2))

private theorem add_value (n : ℕ) (b : Bool) (x y : Val (word n)) :
    ∃ k, b.toNat + Lookup.value n x + Lookup.value n y =
      Lookup.value n (addBits n (b, x, y)) + k * 2 ^ n := by
  induction n generalizing b with
  | zero => exact ⟨b.toNat, by simp [Lookup.value]⟩
  | succ n ih =>
    let z := full (b, x.1, y.1)
    obtain ⟨k, hk⟩ := ih z.2 x.2 y.2
    refine ⟨k, ?_⟩
    simp only [Lookup.value, addBits, pow_succ, ← mul_assoc]
    have := full_sum b x.1 y.1
    unfold z at hk
    omega

variable (F : Type) [Field F]

private theorem addBits_net (n : ℕ) : DNet F (args n) (word n) (addBits n) (256 * n + 1) := by
  induction n with
  | zero => exact DNet.table F _ _ _ (by decide)
  | succ n ih =>
    have gate : DNet F (.pair .bit two) two full 256 := by
      obtain ⟨m, hm, hle⟩ := Net.dense (.pair .bit two) two (fun x y => if full x = y then (1 : F) else 0)
      exact ⟨m, hle, hm⟩
    have r := ((Rewire.id .bit).par (.middle .bit (word n) .bit (word n))).comp (.assoc' _ _ _)
    exact ((gate.plug ih).pre r).mono (by omega)

theorem numeric_add (n : ℕ) :
    Circuit F (.pair (.addr n) (.addr n)) (.addr n) (fun x => x.1 + x.2) (10000 * (1 + n)) := by
  have seed := ((Lookup.const_net F .bit false).par (DNet.id F (.pair (word n) (word n)))).pre
    ((Rewire.unit' _).comp (.swap _ _))
  have h := seed.comp (addBits_net F n)
  apply Circuit.of_dnet (.refl _) (.refl _) (h.mono (n := 10000 * (1 + n)) (by simp [wd]; omega))
  intro x
  simp only [Equiv.coe_refl, Function.comp_id]
  rw [decode_pair, ← code_addr]
  congr 1
  apply Fin.ext
  change Lookup.value n (addBits n (false, x)) = (Lookup.value n x.1 + Lookup.value n x.2) % 2 ^ n
  obtain ⟨k, hk⟩ := add_value n false x.1 x.2
  simp only [Bool.toNat_false, zero_add] at hk
  rw [hk, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (Control.value_lt ..)]

end Unification.OmegaNetworks.Compression.Coloring
end

section
/-!
# A circuit for alternating colours

Keep the orbit minimum and the next pointer at every position.
Two gathers and a pointwise minimum double the range in one step.
-/

namespace Unification.OmegaNetworks.Compression.Coloring

private abbrev tables (h : ℕ) := Format.pair (Perm h) (Perm h)

private def tick (h : ℕ) (x : (tables h).obj) : (tables h).obj :=
  (x.1 ∘ x.1, fun i => min (x.2 i) (x.2 (x.1 i)))

private theorem ticks (h k : ℕ) (P : B h → B h) :
    (tick h)^[k] (P, id) = (jump P k, low P k) := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply', ih]; rfl

variable (F : Type) [Field F]

theorem cheap_colour (h : ℕ) :
    Cheap F h h (.pair (Perm h) (Perm h)) (.vec h .bit) (fun x => colour h x.1 x.2) 50 := by
  have hw : (tables h).width ≤ 2 ^ h * (100 + h) ^ 2 := by
    simp only [Format.width_pair, Format.width_vec, Format.width_addr, ← mul_add]
    gcongr
    nlinarith
  have hv : (Perm h).width ≤ 2 ^ h * (100 + h) ^ 2 :=
    le_trans (by rw [Format.width_pair]; omega) hw
  have base := Cheap.id F hw
  have first := base.fst
  have second := base.snd
  have minimum : Cheap F 0 h (.pair (.addr h) (.addr h)) (.addr h) (fun x => min x.1 x.2) 3 :=
    ⟨_, numeric_min F h, by simp only [Format.width_addr, Format.width_pair]; ring_nf; omega⟩
  have cmp : Cheap F 0 h (.pair (.addr h) (.addr h)) .bit (fun x => decide (x.1 < x.2)) 3 :=
    ⟨_, numeric_lt F h, by
      simp only [Format.width_addr, Format.width_pair]
      have := Format.width_bit
      ring_nf
      omega⟩
  have gather := Cheap.lookup F h h (.addr h) le_rfl (Format.width_addr h).le
  have stride := (first.pair first).comp gather
  have next := (second.pair first).comp gather
  have merge := (second.pair next).zip.comp (Cheap.map _ (fun _ : B h => minimum))
  have step : Cheap F h h (tables h) (tables h) (tick h) 15 :=
    (stride.pair merge).mono (by decide)
  have start := next.pair (Cheap.const F hw hv id)
  have scan := (start.comp (step.iterate le_rfl)).snd
  have mins : Cheap F h h (tables h) (Perm h) (fun x => low (x.2 ∘ x.1) h) 20 := by
    convert scan.mono (d := 20) (by decide) using 1
    funext x
    exact (congrArg Prod.snd (ticks h h (x.2 ∘ x.1))).symm
  have mirror := (mins.pair first).comp gather
  exact ((mins.pair mirror).zip.comp (Cheap.map _ (fun _ : B h => cmp))).mono (by decide)

end Unification.OmegaNetworks.Compression.Coloring
end

section
/-!
# Computing balanced edge splits

Sort edges by endpoint and activity. At every active edge, use the
inverse order to find its rank, pair neighboring ranks, and retrieve
the partner. The two resulting arrays determine the colouring.
-/

namespace Unification.OmegaNetworks.Compression.Coloring

abbrev GraphInput (h k : ℕ) := Format.pair (.pair (.vec h (.addr k)) (.vec h (.addr k))) (.vec h .bit)

theorem graph_width (h k : ℕ) : (GraphInput h k).width = 2 ^ h * (2 * k + 1) := by
  simp only [Format.width_pair, Format.width_vec, Format.width_addr]
  rw [Format.width_bit]; ring

variable (F : Type) [Field F]

theorem cheap_select (n : ℕ) :
    Cheap F 0 n (.pair (.pair (.addr n) (.addr n)) .bit) (.addr n)
      (fun x => if x.2 then x.1.1 else x.1.2) 3 :=
  ⟨_, numeric_select F n, by
    simp only [Format.width_pair, Format.width_addr]
    rw [Format.width_bit]; ring_nf; omega⟩

private abbrev endInput (h k : ℕ) := Format.pair (.vec h (.addr k)) (.vec h .bit)

theorem cheap_partner (h k : ℕ) :
    Cheap F h (h + k) (.pair (.vec h (.addr k)) (.vec h .bit)) (Perm h)
      (fun x => partner x.1 x.2) 120 := by
  have hi : (endInput h k).width ≤ 2 ^ h * (100 + (h + k)) ^ 1 := by
    simp only [Format.width_pair, Format.width_vec, Format.width_addr, ← mul_add, pow_one]
    rw [Format.width_bit]; apply Nat.mul_le_mul_left; omega
  have hp : (Perm h).width ≤ 2 ^ h * (100 + (h + k)) ^ 1 := by
    simp only [Format.width_vec, Format.width_addr, pow_one]; apply Nat.mul_le_mul_left; omega
  have base := Cheap.id F hi
  have self := Cheap.const F hi hp id
  have flip := Cheap.const F hi hp (toggle h)
  have get := Cheap.lookup F h (h + k) (.addr h) (by omega) (by rw [Format.width_addr]; omega)
  have perm := cheap_permutation F h k
  obtain ⟨f, hf, he⟩ := cheap_inverse F h
  have inv' : Cheap F h (h + k) (endInput h k) (Perm h)
      (fun x => ⇑(permutation x.1 x.2).symm) 101 := by
    convert (perm.comp (hf.widen (l := h + k) (by omega))).mono (d := 101) (by decide) using 1
    funext x
    exact (he _).symm
  have other := (perm.pair ((flip.pair inv').comp get)).comp get
  have args := ((other.pair self).zip.pair base.snd).zip
  have choose := Cheap.map _ (fun _ : B h => (cheap_select F h).widen (l := h + k) (by omega))
  exact (args.comp choose).mono (by decide)

theorem cheap_split (h k : ℕ) :
    Cheap F h (h + k) (GraphInput h k) (.vec h .bit) (fun x => split x.1.1 x.1.2 x.2) 130 := by
  have hw : (GraphInput h k).width ≤ 2 ^ h * (100 + (h + k)) ^ 2 := by
    rw [graph_width]; apply Nat.mul_le_mul_left; ring_nf; omega
  have base := Cheap.id F hw
  have other := cheap_partner F h k
  have left := (base.fst.fst.pair base.snd).comp other
  have right := (base.fst.snd.pair base.snd).comp other
  exact ((left.pair right).comp ((cheap_colour F h).widen (l := h + k) (by omega))).mono (by decide)

end Unification.OmegaNetworks.Compression.Coloring
end

/-!
# A perfect matching at arbitrary positive degree

Enlarge the edge array by one bit. Its second half contains a fixed
dummy matching of the supported vertices. Give each real and dummy
edge the quotient and remainder, respectively, when a power of two
is divided by the degree. Repeated halving deletes every dummy edge.
-/

noncomputable section
namespace Unification.OmegaNetworks.Compression.Coloring

variable {h k : ℕ}

def degree (f : Fin (2 ^ h) → Fin (2 ^ k)) (x : Fin (2 ^ h) → Bool) (j : Fin (2 ^ k)) :=
  (Finset.univ.filter fun i => x i = true ∧ f i = j).card

def Regular (S : Finset (Fin (2 ^ k))) (d : ℕ) (L R : Fin (2 ^ h) → Fin (2 ^ k))
    (x : Fin (2 ^ h) → Bool) : Prop :=
  (∀ j, degree L x j = if j ∈ S then d else 0) ∧
  (∀ j, degree R x j = if j ∈ S then d else 0)

def halves (h : ℕ) : Fin (2 ^ h) ⊕ Fin (2 ^ h) ≃ Fin (2 ^ (h + 1)) :=
  finSumFinEquiv.trans (finCongr (by rw [pow_succ, mul_two]))

def join {α : Type} (f g : Fin (2 ^ h) → α) := Sum.elim f g ∘ (halves h).symm

def dummyLabel (S : Finset (Fin (2 ^ k))) (i : Fin (2 ^ h)) : Fin (2 ^ k) :=
  if ha : i.val < S.card then (S.equivFin.symm ⟨i.val, ha⟩).val else 0

def dummy (h : ℕ) : Fin (2 ^ (h + 1)) → Bool := join (fun _ => false) (fun _ => true)

def weights (S : Finset (Fin (2 ^ k))) (d : ℕ) (x : Fin (2 ^ h) → Bool) :=
  join (fun i => if x i then 2 ^ (h + 1) / d else 0)
    (fun i => if i.val < S.card then 2 ^ (h + 1) % d else 0)

def matching (S : Finset (Fin (2 ^ k))) (d : ℕ) (L R : Fin (2 ^ h) → Fin (2 ^ k))
    (x : Fin (2 ^ h) → Bool) (i : Fin (2 ^ h)) : Bool :=
  let y := (halve (join L (dummyLabel S)) (join R (dummyLabel S)) (dummy h))^[h + 1]
    (weights S d x)
  decide (y (halves h (.inl i)) = 1)

private theorem sum_halves (m : Fin (2 ^ (h + 1)) → ℕ) :
    ∑ i, m i = ∑ i, m (halves h (.inl i)) + ∑ i, m (halves h (.inr i)) := by
  rw [← (halves h).sum_comp, Fintype.sum_sum_type]

private theorem stock_join (f g : Fin (2 ^ h) → Fin (2 ^ k)) (m : Fin (2 ^ (h + 1)) → ℕ)
    (j : Fin (2 ^ k)) :
    stock (join f g) m j = stock f (fun i => m (halves h (.inl i))) j +
      stock g (fun i => m (halves h (.inr i))) j := by
  simp only [stock, Finset.sum_filter]
  rw [sum_halves]
  simp only [join, Function.comp_apply, Equiv.symm_apply_apply, Sum.elim_inl, Sum.elim_inr]

private theorem stock_uniform (f : Fin (2 ^ h) → Fin (2 ^ k)) (x : Fin (2 ^ h) → Bool)
    (a : ℕ) (j : Fin (2 ^ k)) :
    stock f (fun i => if x i then a else 0) j = degree f x j * a := by
  unfold stock degree
  rw [← Finset.sum_filter, Finset.sum_const, Finset.filter_filter]
  simp only [and_comm, nsmul_eq_mul, Nat.cast_id]

private theorem dummy_degree (S : Finset (Fin (2 ^ k))) (hs : S.card ≤ 2 ^ h) (j : Fin (2 ^ k)) :
    degree (dummyLabel (h := h) S) (fun i => decide (i.val < S.card)) j =
      if j ∈ S then 1 else 0 := by
  let P := Finset.univ.filter (fun i : Fin (2 ^ h) => i.val < S.card ∧ dummyLabel S i = j)
  suffices P.card = if j ∈ S then 1 else 0 by simpa [P, degree] using this
  by_cases hj : j ∈ S
  · let i := (S.equivFin ⟨j, hj⟩).castLE hs
    have h : P = {i} := by
      ext t
      simp only [P, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      constructor
      · rintro ⟨ht, he⟩
        rw [dummyLabel, dite_eq_left ht] at he
        have hh : S.equivFin.symm ⟨t.val, ht⟩ = ⟨j, hj⟩ := Subtype.ext he
        exact Fin.ext (congrArg (fun t : Fin S.card => t.val) (S.equivFin.symm_apply_eq.mp hh))
      · rintro rfl
        simp [dummyLabel, i]
    simp [h, hj]
  · have h : P = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro i hi
      obtain ⟨ht, he⟩ := (Finset.mem_filter.mp hi).2
      rw [dummyLabel, dite_eq_left ht] at he
      exact hj (he ▸ (S.equivFin.symm ⟨i.val, ht⟩).property)
    simp [h, hj]

variable {S : Finset (Fin (2 ^ k))} {d : ℕ} {L R : Fin (2 ^ h) → Fin (2 ^ k)} {x : Fin (2 ^ h) → Bool}

private theorem regular_stock (hs : S.card ≤ 2 ^ h)
    (he : ∀ j, degree L x j = if j ∈ S then d else 0) (j : Fin (2 ^ k)) :
    stock (join L (dummyLabel S)) (weights S d x) j = if j ∈ S then 2 ^ (h + 1) else 0 := by
  rw [stock_join]
  simp only [weights, join, Function.comp_apply, Equiv.symm_apply_apply, Sum.elim_inl, Sum.elim_inr]
  have hg := stock_uniform (dummyLabel (h := h) S) (fun i => decide (i.val < S.card))
    (2 ^ (h + 1) % d) j
  simp only [decide_eq_true_eq, dummy_degree S hs] at hg
  rw [stock_uniform, he, hg]
  by_cases hj : j ∈ S
  · simp only [hj, ite_true, one_mul, Nat.div_add_mod]
  · simp [hj]

private theorem few_dummies (hd : 1 ≤ d) (hs : S.card * d ≤ 2 ^ h) :
    dummyStock (dummy h) (weights S d x) < 2 ^ (h + 1) := by
  rw [dummyStock, Finset.sum_filter, sum_halves]
  simp only [dummy, weights, join, Function.comp_apply, Equiv.symm_apply_apply,
    Sum.elim_inl, Sum.elim_inr, Bool.false_eq_true, ite_false, ite_true, Finset.sum_const_zero, zero_add]
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, Nat.cast_id]
  have hb : (Finset.univ.filter fun i : Fin (2 ^ h) => i.val < S.card).card ≤ S.card := by
    refine le_trans (Finset.card_le_card_of_injOn (t := Finset.range S.card)
      Fin.val ?_ Fin.val_injective.injOn) (Finset.card_range _).le
    exact fun _ hi => Finset.mem_range.mpr (Finset.mem_filter.mp hi).2
  exact ((Nat.mul_le_mul hb (Nat.mod_lt _ hd).le).trans hs).trans_lt
    (by rw [pow_succ]; have := Nat.two_pow_pos h; omega)

theorem Regular.matching (he : Regular S d L R x) (hd : 1 ≤ d) (hs : S.card * d ≤ 2 ^ h) :
    Regular S 1 L R (matching S d L R x) ∧ ∀ i, matching S d L R x i = true → x i = true := by
  have sz := (Nat.le_mul_of_pos_right _ hd).trans hs
  let y := (halve (join L (dummyLabel S)) (join R (dummyLabel S)) (dummy h))^[h + 1] (weights S d x)
  obtain ⟨hl, hr, hm, hz⟩ := perfect S (regular_stock sz he.1) (regular_stock sz he.2) (few_dummies hd hs)
  have hz' (i : Fin (2 ^ h)) : y (halves h (.inr i)) = 0 := hz _ (by simp [dummy, join])
  let Y := Unification.OmegaNetworks.Compression.Coloring.matching S d L R x
  have hy (i) : Y i = true ↔ y (halves h (.inl i)) = 1 := decide_eq_true_iff
  have aux (p : Fin (2 ^ h) → Fin (2 ^ k))
      (hp : ∀ j, stock (join p (dummyLabel S)) y j = if j ∈ S then 1 else 0) (j : Fin (2 ^ k)) :
      degree p Y j = if j ∈ S then 1 else 0 := by
    let m (i) := y (halves h (.inl i))
    have hv (k) : stock p m k = if k ∈ S then 1 else 0 := by
      rw [← hp, stock_join]
      simp [stock, hz', m]
    have hunit : m = (fun i => if Y i then 1 else 0) := by
      funext i
      have hh : m i ≤ stock p m (p i) := Finset.single_le_sum (fun _ _ => Nat.zero_le _) (by simp)
      rw [hv] at hh
      simp only [hy]
      change m i = if m i = 1 then 1 else 0
      split_ifs at * <;> omega
    simpa [hunit, stock_uniform] using hv j
  refine ⟨⟨aux L hl, aux R hr⟩, fun i hi => ?_⟩
  have hc : y (halves h (.inl i)) ≤ weights S d x (halves h (.inl i)) := hm _
  rw [(hy i).mp hi] at hc
  by_contra e
  simp [weights, join, e] at hc

end Unification.OmegaNetworks.Compression.Coloring

/-!
# Parallel bisection of a regular bipartite graph

At odd degree a perfect matching takes the last colour. In the even
remainder, append the split bit to both endpoints. This encodes *both*
subproblems on the original edge array. One recursive call suffices.
-/

noncomputable section
namespace Unification.OmegaNetworks.Compression.Coloring

variable {h k : ℕ}

def retired (S : Finset (B k)) (d : ℕ) (L R : B h → B k)
    (x : B h → Bool) : B h → Bool :=
  if d % 2 = 0 then fun _ => false else matching S d L R x

def rest (x y : B h → Bool) (i : B h) := x i && !y i

def enlarge (S : Finset (B k)) : Finset (B (k + 1)) :=
  (S ×ˢ Finset.univ).image (Function.uncurry double)

def nextEnd (L : B h → B k) (b : B h → Bool) (i : B h) :=
  double (L i) (b i)

def combine (d : ℕ) (z b : Bool) (j : B h) : B h :=
  ⟨(if z then d - 1 else 2 * j.val + b.toNat) % 2 ^ h, Nat.mod_lt _ (Nat.two_pow_pos h)⟩

def recurse {k : ℕ} (fuel : ℕ) (S : Finset (B k)) (d : ℕ) (L R : B h → B k)
    (x : B h → Bool) : B h → B h :=
  match fuel with
  | 0 => fun _ => 0
  | n + 1 =>
    let y := retired S d L R x
    let a := rest x y
    let b := split L R a
    let c := recurse n (enlarge S) (d / 2) (nextEnd L b) (nextEnd R b) a
    fun i => combine d (y i) (b i) (c i)

def colours (S : Finset (B k)) (d : ℕ) (L R : B h → B k)
    (x : B h → Bool) : B h → B h :=
  recurse (h + 1) S d L R x

variable {S : Finset (B k)} {d : ℕ} {L R : B h → B k}
variable {x y : B h → Bool} {i j : B h}

private theorem degree_pos (hi : x i = true) : 0 < degree L x (L i) :=
  Finset.card_pos.mpr ⟨i, by simp [hi]⟩

private theorem Regular.degree_pos (he : Regular S d L R x) (hi : x i = true) : 0 < d := by
  have hp := Coloring.degree_pos (L := L) hi
  rw [he.1] at hp
  split_ifs at hp <;> omega

private theorem Regular.unique (he : Regular S d L R x) (hd : d ≤ 1)
    (hi : x i = true) (hj : x j = true) (hp : L i = L j ∨ R i = R j) : i = j := by
  have aux (f : B h → B k) (hf : ∀ u, degree f x u = if u ∈ S then d else 0)
      (eq : f i = f j) : i = j := by
    have hn : degree f x (f i) ≤ 1 := by rw [hf]; split <;> omega
    exact Finset.card_le_one.mp hn i (by simp [hi]) j (by simp [hj, eq])
  exact hp.elim (aux L he.1) (aux R he.2)

private theorem outgoing (he : Regular S d L R x) (hs : S.card * d ≤ 2 ^ h) :
    Regular S (d % 2) L R (retired S d L R x) ∧ ∀ i, retired S d L R x i = true → x i = true := by
  by_cases hd : d % 2 = 0
  · simp [retired, hd, Regular, degree]
  · rw [retired, ite_eq_right hd, show d % 2 = 1 by omega]
    exact he.matching (by omega) hs

private theorem remaining (he : Regular S d L R x) (hy : Regular S (d % 2) L R y)
    (hsub : ∀ i, y i = true → x i = true) :
    Regular S (2 * (d / 2)) L R (rest x y) := by
  have aux (f : B h → B k) (j : B k) :
      degree f (rest x y) j + degree f y j = degree f x j := by
    let U := Finset.univ.filter (fun i => x i = true ∧ f i = j)
    let V := Finset.univ.filter (fun i => y i = true ∧ f i = j)
    have h : V ⊆ U := by
      intro i hi
      obtain ⟨hi, he⟩ := (Finset.mem_filter.mp hi).2
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsub i hi, he⟩
    have hz : Finset.univ.filter (fun i => rest x y i = true ∧ f i = j) = U \ V := by
      ext i
      cases e : y i <;> simp [U, V, rest, e]
    unfold degree
    rw [hz]
    exact Finset.card_sdiff_add_card_eq_card h
  constructor
  · intro j
    have := aux L j
    rw [he.1, hy.1] at this
    split_ifs at * <;> omega
  · intro j
    have := aux R j
    rw [he.2, hy.2] at this
    split_ifs at * <;> omega

private theorem double_eq {i j : B k} {a b : Bool} :
    double i a = double j b ↔ i = j ∧ a = b := by
  rw [Fin.ext_iff]
  cases a <;> cases b <;> simp [double, Fin.ext_iff] <;> omega

private theorem double_surj (i : B (k + 1)) : ∃ j : B k, ∃ b, double j b = i := by
  have hi := i.isLt
  simp only [pow_succ] at hi
  refine ⟨⟨i.val / 2, by omega⟩, decide (i.val % 2 = 1), Fin.ext ?_⟩
  by_cases e : i.val % 2 = 1 <;> simp [double, e] <;> omega

private theorem mem_enlarge (u : B k) (b : Bool) : double u b ∈ enlarge S ↔ u ∈ S := by
  simp only [enlarge, Finset.mem_image, Finset.mem_product, Finset.mem_univ, and_true]
  constructor
  · rintro ⟨⟨i, z⟩, hi, he⟩
    exact (double_eq.mp he).1 ▸ hi
  · exact fun h => ⟨(u, b), h, rfl⟩

private theorem enlarge_cost (hs : S.card * d ≤ 2 ^ h) : (enlarge S).card * (d / 2) ≤ 2 ^ h := by
  have he : (enlarge S).card ≤ S.card * 2 :=
    Finset.card_image_le.trans_eq (by simp)
  calc
    _ ≤ S.card * 2 * (d / 2) := Nat.mul_le_mul_right _ he
    _ ≤ S.card * d := by rw [mul_assoc]; exact Nat.mul_le_mul_left _ (by omega)
    _ ≤ _ := hs

private theorem bisect (he : Regular S (2 * d) L R x) :
    Regular (enlarge S) d (nextEnd L (split L R x)) (nextEnd R (split L R x)) x := by
  have even (f : B h → B k) (hf : ∀ j, degree f x j = if j ∈ S then 2 * d else 0) :
      EvenFibers f x := by
    intro j
    change Even (degree f x j)
    rw [hf]
    split
    · exact ⟨d, two_mul d⟩
    · exact ⟨0, rfl⟩
  have eq (u : B (k + 1)) :
      degree (nextEnd L (split L R x)) x u = (if u ∈ enlarge S then d else 0) ∧
      degree (nextEnd R (split L R x)) x u = (if u ∈ enlarge S then d else 0) := by
    obtain ⟨j, b, rfl⟩ := double_surj u
    obtain ⟨hl, hr⟩ := split_balanced (even L he.1) (even R he.2) j b
    change _ = degree L x j at hl
    change _ = degree R x j at hr
    rw [he.1] at hl
    rw [he.2] at hr
    simp only [degree, nextEnd, mem_enlarge, double_eq]
    split_ifs at * <;> omega
  exact ⟨fun u => (eq u).1, fun u => (eq u).2⟩

private def Proper (d : ℕ) (L R : B h → B k) (x : B h → Bool) (c : B h → B h) :=
  ∀ i, x i = true → (c i).val < d ∧
    ∀ j, x j = true → c i = c j → (L i = L j ∨ R i = R j) → i = j

private theorem merge_proper {b : B h → Bool} {c : B h → B h} (hd : d ≤ 2 ^ h)
    (hy : Regular S (d % 2) L R y)
    (hc : Proper (d / 2) (nextEnd L b) (nextEnd R b) (rest x y) c) :
    Proper d L R x (fun i => combine d (y i) (b i) (c i)) := by
  let out i := combine d (y i) (b i) (c i)
  have literal (i : B h) (hi : x i = true) :
      (y i = true ∧ d % 2 = 1 ∧ (out i).val = d - 1) ∨
      (rest x y i = true ∧ (out i).val = 2 * (c i).val + (b i).toNat ∧
        (out i).val < 2 * (d / 2)) := by
    cases ey : y i
    · have hi' : rest x y i = true := by simp [rest, hi, ey]
      have hb : (b i).toNat < 2 := by cases b i <;> decide
      have ht := (hc i hi').1
      have he : (out i).val = 2 * (c i).val + (b i).toNat := by
        simp only [out, combine, ey, Bool.false_eq_true, ite_false]
        exact Nat.mod_eq_of_lt (by omega)
      exact .inr ⟨hi', he, by omega⟩
    · have ht := hy.degree_pos ey
      refine .inl ⟨rfl, by omega, ?_⟩
      simp only [out, combine, ey, ite_true]
      exact Nat.mod_eq_of_lt (by omega)
  intro i hi
  change (out i).val < d ∧ _
  refine ⟨by rcases literal i hi with h | h <;> omega, ?_⟩
  intro j hj he eq
  change out i = out j at he
  have hv := congrArg Fin.val he
  rcases literal i hi with ⟨hi, hdi, ei⟩ | ⟨hi, ei, hdi⟩ <;>
    rcases literal j hj with ⟨hj, hdj, ej⟩ | ⟨hj, ej, hdj⟩
  · exact hy.unique (by omega) hi hj eq
  · omega
  · omega
  · have ee : double (c i) (b i) = double (c j) (b j) :=
      Fin.ext (ei.symm.trans (hv.trans ej))
    obtain ⟨ec, eb⟩ := double_eq.mp ee
    apply (hc i hi).2 j hj ec
    exact eq.imp (fun h => double_eq.mpr ⟨h, eb⟩) (fun h => double_eq.mpr ⟨h, eb⟩)

private theorem proper (fuel : ℕ) (hd : d ≤ 2 ^ h) (hf : d < 2 ^ fuel)
    (hs : S.card * d ≤ 2 ^ h) (he : Regular S d L R x) :
    Proper d L R x (recurse fuel S d L R x) := by
  induction fuel generalizing k d x with
  | zero =>
    intro i hi
    have := he.degree_pos hi
    simp only [pow_zero] at hf
    omega
  | succ fuel ih =>
    obtain ⟨hy, hsub⟩ := outgoing he hs
    have hr := bisect (remaining he hy hsub)
    rw [pow_succ] at hf
    have hp := ih (d := d / 2) (by omega) (by omega) (enlarge_cost hs) hr
    rw [recurse]
    exact merge_proper hd hy hp

theorem edge_coloring {h k : ℕ} (S : Finset (B k)) (d : ℕ) (hd : d ≤ 2 ^ h)
    (hs : S.card * d ≤ 2 ^ h) (L R : B h → B k) (x : B h → Bool) (he : Regular S d L R x) :
    ∀ i, x i = true → (colours S d L R x i).val < d ∧
      ∀ j, x j = true → colours S d L R x i = colours S d L R x j →
        (L i = L j ∨ R i = R j) → i = j :=
  proper (h + 1) hd (by rw [pow_succ]; have := Nat.two_pow_pos h; omega) hs he

end Unification.OmegaNetworks.Compression.Coloring

noncomputable section

/-! # Indexing the three stages of a product permutation -/

namespace Unification.OmegaNetworks.Compression.Coloring

structure Chart (h : ℕ) where
  base : B h → B h
  location : B h → B h
  mask : B h → Bool
  support : Finset (B h)
  degree : ℕ

namespace Chart

variable {h : ℕ} (p : Chart h)

def label (y : B h → B h) := colours p.support p.degree p.base (p.base ∘ y) p.mask

def route (b c : B h → B h) (i : B h) : B h :=
  if p.mask i then p.location (b i + c i) else i

def left (y : B h → B h) := p.route p.base (p.label y)
def right (y : B h → B h) := p.route (p.base ∘ y) (p.label y)

def run (inv : (B h → B h) → (B h → B h)) (y : B h → B h) :=
  (y ∘ inv (p.right y), p.right y ∘ inv (p.left y), p.left y)

end Chart
end Unification.OmegaNetworks.Compression.Coloring
end

noncomputable section
namespace Unification.OmegaNetworks.Compression.Coloring

open scoped Classical
variable {V : Type*} {t q : ℕ} (e : V ↪ B q) (R : V → (B t → V) → Prop)

def encode (V : Type*) [Fintype V] : V ↪ B (Fintype.card V) :=
  (Fintype.equivFin V).toEmbedding.trans (Fin.castLEEmb Nat.lt_two_pow_self.le)

end Unification.OmegaNetworks.Compression.Coloring
end

/-!
# Three-stage routing on a packed product

At each end of an edge, add the edge colour to the fixed offset of
its fiber. Proper colouring makes both assignments permutations.
Composing one with the inverse of the other moves between fibers
while preserving colour.
-/

noncomputable section
namespace Unification.OmegaNetworks.Compression.Coloring

variable {h d : ℕ} {X A : Type} [Fintype X] [Fintype A]

private def packIndex (hs : Fintype.card A * d ≤ 2 ^ h) : A × Fin d ↪ B h :=
  (((Fintype.equivFin A).prodCongr (.refl _)).trans finProdFinEquiv).toEmbedding.trans
    (Fin.castLEEmb hs)

private def offset (hs : Fintype.card A * d ≤ 2 ^ h) (hd : 0 < d) : A ↪ B h :=
  ⟨fun i => packIndex hs (i, ⟨0, hd⟩), fun _ _ he => congrArg Prod.fst ((packIndex hs).injective he)⟩

private theorem offset_add (hs : Fintype.card A * d ≤ 2 ^ h) (hd : 0 < d)
    (i : A) (j : B h) (hj : j.val < d) :
    offset hs hd i + j = packIndex hs (i, ⟨j.val, hj⟩) := by
  apply Fin.ext
  change ((finProdFinEquiv (Fintype.equivFin A i, ⟨0, hd⟩)).val + j.val) % 2 ^ h =
    (finProdFinEquiv (Fintype.equivFin A i, ⟨j.val, hj⟩)).val
  have hl := (finProdFinEquiv (Fintype.equivFin A i, ⟨j.val, hj⟩)).isLt.trans_le hs
  simp only [finProdFinEquiv_apply_val, zero_add] at hl ⊢
  rw [Nat.add_comm, Nat.mod_eq_of_lt hl]

private theorem degree_packed (t : X ≃ A × Fin d) (e : X ↪ B h) (o : A ↪ B h)
    (mask : B h → Bool) (hm : ∀ i, mask i = true ↔ ∃ z, e z = i)
    (f : B h → B h) (hf : ∀ i, f (e i) = o (t i).1) (j : B h) :
    degree f mask j = if j ∈ Finset.univ.image o then d else 0 := by
  classical
  unfold degree
  by_cases hi : j ∈ Finset.univ.image o
  · rw [ite_eq_left hi]
    obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp hi
    let z (a : Fin d) := e (t.symm (u, a))
    have hz : Function.Injective z := fun _ _ hh =>
      congrArg Prod.snd (t.symm.injective (e.injective hh))
    have he : (Finset.univ.filter (fun i => mask i = true ∧ f i = o u)) = Finset.univ.image z := by
      ext i
      simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, hm]
      constructor
      · rintro ⟨⟨v, rfl⟩, hv⟩
        rw [hf] at hv
        refine ⟨(t v).2, ?_⟩
        simp [z, ← o.injective hv]
      · rintro ⟨a, rfl⟩
        exact ⟨⟨t.symm (u, a), rfl⟩, by simp [z, hf]⟩
    rw [he, Finset.card_image_of_injective _ hz, Finset.card_fin]
  · rw [ite_eq_right hi, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    intro i hit
    obtain ⟨⟨v, rfl⟩, hv⟩ := And.imp_left (hm i).mp (Finset.mem_filter.mp hit).2
    exact hi (Finset.mem_image.mpr ⟨(t v).1, Finset.mem_univ _, (hf v).symm.trans hv⟩)

omit [Fintype X] in
private theorem inverse_agrees (e : X ↪ B h) (v : Equiv.Perm X) (f : B h → B h)
    (hf : ∀ i, f (e i) = e (v i)) (hout : ∀ i, (¬∃ z, e z = i) → f i = i)
    (inv : (B h → B h) → (B h → B h)) (hi : ∀ g : Equiv.Perm (B h), inv g = ⇑g.symm) :
    ∀ i, inv f (e (v i)) = e i := by
  have surj : Function.Surjective f := by
    intro j
    by_cases hh : ∃ i, e i = j
    · obtain ⟨i, rfl⟩ := hh
      exact ⟨e (v.symm i), by simp [hf]⟩
    · exact ⟨j, hout _ hh⟩
  let g := Equiv.ofBijective f (Finite.surjective_iff_bijective.mp surj)
  intro i
  rw [← hf]
  change inv g (g (e i)) = e i
  rw [hi, Equiv.symm_apply_apply]

private theorem product_routes [Nonempty X] (t : X ≃ A × Fin d) (e : X ↪ B h)
    (inv : (B h → B h) → (B h → B h)) (hi : ∀ g : Equiv.Perm (B h), inv g = ⇑g.symm) :
    ∃ p : Chart h, ∀ (g : Equiv.Perm X) (y : B h → B h), (∀ i, y (e i) = e (g i)) →
      ∃ w v : Equiv.Perm X, (∀ i, (t (w i)).1 = (t i).1 ∧
        (t (v i)).1 = (t (g i)).1 ∧ (t (w i)).2 = (t (v i)).2) ∧
        (∀ i, (p.run inv y).1 (e (v i)) = e (g i)) ∧
        (∀ i, (p.run inv y).2.1 (e (w i)) = e (v i)) ∧
        (∀ i, (p.run inv y).2.2 (e i) = e (w i)) := by
  classical
  let z := t (Classical.arbitrary X)
  let _ : Nonempty (A × Fin d) := ⟨z⟩
  have hd : 0 < d := Nat.zero_lt_of_lt z.2.isLt
  have hs : Fintype.card A * d ≤ 2 ^ h := by
    simpa [Fintype.card_congr t] using Fintype.card_le_of_injective _ e.injective
  have hd' : d ≤ 2 ^ h :=
    (Nat.le_mul_of_pos_left _ (Fintype.card_pos_iff.mpr ⟨z.1⟩)).trans hs
  let o := offset hs hd
  let p : Chart h :=
    { base := fun i => o (t (Function.invFun e i)).1
      location := fun i => e (t.symm (Function.invFun (packIndex hs) i))
      support := Finset.univ.image o
      mask := fun i => decide (∃ j, e j = i)
      degree := d }
  have hmask (i) : p.mask i = true ↔ ∃ j, e j = i := decide_eq_true_iff
  have live (i) : p.mask (e i) = true := (hmask _).mpr ⟨i, rfl⟩
  have base (i) : p.base (e i) = o (t i).1 := by
    simp only [p, Function.leftInverse_invFun e.injective i]
  have loc (a : A) (i : B h) (hi : i.val < d) :
      p.location (o a + i) = e (t.symm (a, ⟨i.val, hi⟩)) := by
    rw [offset_add hs hd a i hi]
    exact congrArg (e ∘ t.symm) (Function.leftInverse_invFun (packIndex hs).injective _)
  refine ⟨p, fun g y hy => ?_⟩
  have target (i) : (p.base ∘ y) (e i) = o (t (g i)).1 := by simp only [Function.comp_apply, hy, base]
  have reg : Regular p.support d p.base (p.base ∘ y) p.mask :=
    ⟨degree_packed t e o p.mask hmask _ base,
     degree_packed (g.trans t) e o p.mask hmask _ target⟩
  have bound : p.support.card * d ≤ 2 ^ h := by
    simpa only [p, Finset.card_image_of_injective _ o.injective, Finset.card_univ] using hs
  have col := edge_coloring p.support d hd' bound p.base (p.base ∘ y) p.mask reg
  let c (i : X) : Fin d := ⟨(p.label y (e i)).val, (col _ (live i)).1⟩
  have route (f : B h → B h) (u : X → A) (hu : ∀ i, f (e i) = o (u i))
      (hf : f = p.base ∨ f = p.base ∘ y) :
      ∃ v : Equiv.Perm X, (∀ i, t (v i) = (u i, c i)) ∧
        (∀ i, p.route f (p.label y) (e i) = e (v i)) ∧
        (∀ i, inv (p.route f (p.label y)) (e (v i)) = e i) := by
    let move i := t.symm (u i, c i)
    have inject : Function.Injective move := by
      intro i j he
      obtain ⟨hl, hr⟩ := Prod.mk.inj (t.symm.injective he)
      have ends : f (e i) = f (e j) := by rw [hu, hu, hl]
      apply e.injective
      apply (col _ (live i)).2 _ (live j) (Fin.ext (congrArg (fun z : Fin d => z.val) hr))
      rcases hf with rfl | rfl
      · exact .inl ends
      · exact .inr ends
    let v := Equiv.ofBijective move inject.bijective_of_finite
    have hv (i) : p.route f (p.label y) (e i) = e (v i) := by
      rw [Chart.route, ite_eq_left (live i), hu, loc _ _ (c i).isLt]
      rfl
    exact ⟨v, fun _ => t.apply_symm_apply _, hv,
      inverse_agrees e v _ hv (fun i h => ite_eq_right (mt (hmask i).mp h)) inv hi⟩
  obtain ⟨w, hw, hl, hil⟩ := route _ (fun i => (t i).1) base (.inl rfl)
  obtain ⟨v, hv, hr, hir⟩ := route _ (fun i => (t (g i)).1) target (.inr rfl)
  refine ⟨w, v, fun i => by simp only [hw, hv, and_self], ?_, ?_, hl⟩
  · intro i
    exact (congrArg y (hir i)).trans (hy i)
  · intro i
    exact (congrArg (p.right y) (hil i)).trans (hr i)

theorem chart_exists (h : ℕ) (X C A D : Type) [Fintype X] [Fintype C] [Fintype A] [Fintype D]
    (s : X ≃ C × (A × D)) (e : X ↪ B h) (inv : (B h → B h) → (B h → B h))
    (hi : ∀ g : Equiv.Perm (B h), inv g = ⇑g.symm) :
    ∃ p : Chart h, ∀ (g : Equiv.Perm X), (∀ i, (s (g i)).1 = (s i).1) →
      ∀ y : (Perm h).obj, (∀ i, y (e i) = e (g i)) →
      ∃ u v w : Equiv.Perm X, g = u * v * w ∧
        (∀ i, (s (u i)).1 = (s i).1 ∧ (s (u i)).2.1 = (s i).2.1) ∧
        (∀ i, (s (v i)).1 = (s i).1 ∧ (s (v i)).2.2 = (s i).2.2) ∧
        (∀ i, (s (w i)).1 = (s i).1 ∧ (s (w i)).2.1 = (s i).2.1) ∧
        (∀ i, (p.run inv y).1 (e i) = e (u i)) ∧ (∀ i, (p.run inv y).2.1 (e i) = e (v i)) ∧
        (∀ i, (p.run inv y).2.2 (e i) = e (w i)) := by
  classical
  rcases isEmpty_or_nonempty X with _ | _
  · refine ⟨⟨id, id, fun _ => false, ∅, 0⟩, fun g _ _ _ => ⟨g, 1, 1, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
    · simp
    all_goals exact fun i => isEmptyElim i
  let t := (s.trans (Equiv.prodAssoc C A D).symm).trans
    ((Equiv.refl (C × A)).prodCongr (Fintype.equivFin D))
  obtain ⟨p, hp⟩ := product_routes t e inv hi
  refine ⟨p, fun g hg y hy => ?_⟩
  obtain ⟨w, z, hz, hu, hv, hw⟩ := hp g y hy
  have first (i) : (s (w i)).1 = (s i).1 ∧ (s (w i)).2.1 = (s i).2.1 :=
    Prod.mk.inj (hz i).1
  have last (i) : (s (g i)).1 = (s (z i)).1 ∧ (s (g i)).2.1 = (s (z i)).2.1 :=
    Prod.mk.inj (hz i).2.1.symm
  have middle (i) : (s (z i)).1 = (s (w i)).1 ∧ (s (z i)).2.2 = (s (w i)).2.2 :=
    ⟨(last i).1.symm.trans ((hg i).trans (first i).1.symm),
      (Fintype.equivFin D).injective (hz i).2.2.symm⟩
  refine ⟨g * z⁻¹, z * w⁻¹, w, by simp [mul_assoc], ?_, ?_, first, ?_, ?_, hw⟩
  · intro i
    simpa using last (z.symm i)
  · intro i
    simpa using middle (w.symm i)
  · intro i
    simpa using hu (z.symm i)
  · intro i
    simpa using hv (w.symm i)

end Unification.OmegaNetworks.Compression.Coloring

section
/-! # Comparing the sizes of two colour classes -/

namespace Unification.OmegaNetworks.Compression.Coloring

private def count (h : ℕ) (x : B h → Bool) : B (h + 1) :=
  ⟨Control.histogram x true none, (Control.histogram_le ..).trans_lt
    (Nat.pow_lt_pow_right (by decide) (by omega))⟩

variable (F : Type) [Field F]

private theorem cheap_count (h : ℕ) : Cheap F h h (.vec h .bit) (.addr (h + 1)) (count h) 3 := by
  obtain ⟨L, hL⟩ := Layout.exists_tree .bit h
  have hc := (Control.prefix_net F h).comp (DNet.snd F _ _)
  have hr : Circuit F (.vec h .bit) (.addr (h + 1)) (count h)
      (500 * 2 ^ h * (h + 1) + wd (.pair (tree h (word (h + 1))) (word (h + 1)))) := by
    apply Circuit.of_dnet L.positions (.refl _) hc
    intro x
    change bits (word (h + 1)) (Control.bitPrefix h x).2 =
      bits (word (h + 1)) (Lookup.bits (h + 1) (Control.histogram (L.read x) true none))
    rw [(Control.prefix_eq h x _ (hL _)).2]
  refine ⟨_, hr, ?_⟩
  rw [Format.width_vec, Format.width_bit, Format.width_addr]
  simp only [wd, wd_word, wd_tree]
  have hh := Nat.mul_le_mul_right (h + 1) (Nat.one_le_pow h 2 (by decide))
  ring_nf at hh ⊢
  omega

private abbrev masks (h : ℕ) := Format.pair (.pair (.vec h .bit) (.vec h .bit)) (.vec h .bit)
abbrev Triple := Format.pair (.pair .bit .bit) .bit

private def marked (b : Bool) (x : Triple.obj) : Bool :=
  decide (x.1.1 = true ∧ x.1.2 = true ∧ x.2 = b)

theorem cheap_triple (h : ℕ) (f : Triple.obj → Bool) : Cheap F 0 h Triple .bit f 2 := by
  refine ⟨_, small (F := F) (A := Triple) (by simp [Triple]) _, ?_⟩
  simp only [Format.width_pair]
  rw [Format.width_bit]
  ring_nf
  omega

private theorem cheap_cmp (h : ℕ) :
    Cheap F h h (.pair (.addr (h + 1)) (.addr (h + 1))) .bit
      (fun x => !(decide (x.1 < x.2))) 3 := by
  refine ⟨_, (numeric_lt F (h + 1)).comp (small (F := F) (A := .bit) (by simp) Bool.not), ?_⟩
  rw [Format.width_pair, Format.width_addr, Format.width_bit]
  apply le_trans _ (Nat.le_mul_of_pos_left _ (Nat.two_pow_pos h))
  ring_nf; omega

theorem cheap_minority (h : ℕ) :
    Cheap F h h (.pair (.pair (.vec h .bit) (.vec h .bit)) (.vec h .bit)) .bit
      (fun x => minority x.1.1 x.1.2 x.2) 30 := by
  have hw : (masks h).width ≤ 2 ^ h * (100 + h) ^ 1 := by
    simp only [Format.width_pair, Format.width_vec]
    rw [Format.width_bit, ← mul_add, ← mul_add, pow_one]
    apply Nat.mul_le_mul_left; omega
  have base := Cheap.id F hw
  have get := (base.fst.zip.pair base.snd).zip
  have hc (b : Bool) := (get.comp (Cheap.map _ (fun _ : B h => cheap_triple F h (marked b)))).comp
    (cheap_count F h)
  convert (((hc false).pair (hc true)).comp (cheap_cmp F h)).mono (d := 30) (by decide) using 1
  funext x
  apply Bool.eq_iff_iff.mpr
  simp [minority, count, Control.histogram_none, marked, Function.comp_def]

end Unification.OmegaNetworks.Compression.Coloring
end

section
/-!
# Halving multiplicities with bounded counters

The counters never overflow. A unit is added only at an odd edge of
the chosen colour, after dividing the previous count by two.
-/

namespace Unification.OmegaNetworks.Compression.Coloring

abbrev Weighted (h k r : ℕ) := Format.pair (GraphInput h k) (.vec h (.addr r))

private def reduce {r : ℕ} (v : B r) (b : Bool) : B r :=
  if b then half v + 1 else half v

private theorem reduce_val {r : ℕ} (v : B r) (b : Bool) (hb : b = true → odd v = true) :
    (reduce v b).val = v.val / 2 + if b then 1 else 0 := by
  cases b
  · rfl
  · have hv : v.val % 2 = 1 := of_decide_eq_true (hb rfl)
    have := v.isLt
    change (v.val / 2 + 1 % 2 ^ r) % 2 ^ r = v.val / 2 + 1
    rw [Nat.add_mod_mod, Nat.mod_eq_of_lt (by omega)]

variable {h k r : ℕ}

def halveStep (x : (Weighted h k r).obj) : (Weighted h k r).obj :=
  let a := fun i => odd (x.2 i)
  let c := split x.1.1.1 x.1.1.2 a
  (x.1, fun i => reduce (x.2 i) (a i && (c i == minority x.1.2 a c)))

private theorem halve_val (x : (Weighted h k r).obj) :
    Fin.val ∘ (halveStep x).2 = halve x.1.1.1 x.1.1.2 x.1.2 (Fin.val ∘ x.2) := by
  funext i
  exact reduce_val _ _ (fun h => (Bool.and_eq_true_iff.mp h).1)

theorem halve_steps (x : (Weighted h k r).obj) (d : ℕ) :
    (halveStep^[d] x).1 = x.1 ∧
    Fin.val ∘ (halveStep^[d] x).2 = (halve x.1.1.1 x.1.1.2 x.1.2)^[d] (Fin.val ∘ x.2) := by
  induction d with
  | zero => exact ⟨rfl, rfl⟩
  | succ d ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    refine ⟨ih.1, ?_⟩
    rw [halve_val, ih.1, ih.2]

variable (F : Type) [Field F]

private theorem unary {r : ℕ} {A : Format} {f : B r → A.obj}
    (hw : A.width ≤ 1 + r) (hc : Circuit F (.addr r) A f (1000 * (1 + r))) :
    Cheap F 0 r (.addr r) A f 3 := by
  refine ⟨_, hc, ?_⟩
  rw [Format.width_addr]
  ring_nf
  omega

private theorem cheap_reduce (r : ℕ) :
    Cheap F 0 r (.pair (.addr r) .bit) (.addr r) (fun x => reduce x.1 x.2) 10 := by
  have hw : (Format.pair (.addr r) .bit).width ≤ 2 ^ 0 * (100 + r) ^ 1 := by
    rw [Format.width_pair, Format.width_addr, Format.width_bit]; simp
  have haddr : (Format.addr r).width ≤ 1 + r := by simp
  have base := Cheap.id F hw
  have a := base.fst.comp (unary F haddr (numeric_half F r))
  have b := a.comp (unary F haddr (numeric_inc F r))
  exact (((b.pair a).pair base.snd).comp (cheap_select F r)).mono (by decide)

private theorem broadcast (h t : ℕ) :
    Cheap F h t .bit (.vec h .bit) (fun b _ => b) 1 := by
  apply Cheap.project (c := 0) F _ _ Prod.snd (fun _ _ => rfl)
  · rw [Format.width_bit, pow_zero, mul_one]
    exact Nat.one_le_pow h 2 (by decide)
  · rw [Format.width_vec, Format.width_bit, pow_zero]

theorem cheap_halve (h k r : ℕ) :
    Cheap F h (h + k + r) (Weighted h k r) (Weighted h k r) halveStep 160 := by
  let t := h + k + r
  have hw : (Weighted h k r).width ≤ 2 ^ h * (100 + t) ^ 2 := by
    rw [Format.width_pair, graph_width, Format.width_vec, Format.width_addr, ← mul_add]
    apply Nat.mul_le_mul_left
    dsimp [t]; ring_nf; omega
  have base := Cheap.id F hw
  have m := base.snd
  have bit := unary F (A := .bit) (by rw [Format.width_bit]; omega) (numeric_odd F r)
  have a := m.comp (Cheap.map _ (fun _ : B h => bit.widen (l := t) (by omega)))
  have c := (base.fst.fst.pair a).comp ((cheap_split F h k).widen (l := t) (by omega))
  have hm := cheap_minority F h
  have b := ((base.fst.snd.pair a).pair c).comp (hm.widen (l := t) (by omega))
  have args := ((a.pair c).zip.pair (b.comp (broadcast F h t))).zip
  have mark := cheap_triple F t (fun x => x.1.1 && (x.1.2 == x.2))
  have flag := args.comp (Cheap.map _ (fun _ : B h => mark))
  have next := (m.pair flag).zip.comp
    (Cheap.map _ (fun _ : B h => (cheap_reduce F r).widen (l := t) (by omega)))
  exact (base.fst.pair next).mono (by decide)

end Unification.OmegaNetworks.Compression.Coloring
end

/-!
# Computing a perfect matching

The degree and support are fixed. Append dummy edges, initialize bounded
counters, halve repeatedly, then retain real edges with final count one.
-/

noncomputable section
namespace Unification.OmegaNetworks.Compression.Coloring

variable (F : Type) [Field F] {h k r : ℕ}

private theorem cheap_join (A : Format) (ha : A.width ≤ r) :
    Cheap F h r (.pair (.vec h A) (.vec h A)) (.vec (h + 1) A)
      (fun x => join x.1 x.2) 3 := by
  have hw : 2 ^ h * (2 * A.width) ≤ 2 ^ h * (100 + r) ^ 2 := by
    apply Nat.mul_le_mul_left; nlinarith
  let p (ij : B (h + 1) × A.pins) :=
    Sum.map (fun i => (i, ij.2)) (fun i => (i, ij.2)) ((halves h).symm ij.1)
  apply Cheap.project (c := 2) F _ _ p
  · intro x ⟨i, j⟩
    obtain ⟨i | i, rfl⟩ := (halves h).surjective i <;>
      simp only [p, Equiv.symm_apply_apply, Sum.map_inl, Sum.map_inr] <;>
      change A.code (join x.1 x.2 _) j = _ <;>
      simp only [join, Function.comp_apply, Equiv.symm_apply_apply] <;> rfl
  · rw [Format.width_pair, Format.width_vec, ← mul_add, ← two_mul]
    exact hw
  · rw [Format.width_vec, pow_succ, mul_assoc]; exact hw

private theorem cheap_from_bit {A : Format} (ha : A.width ≤ r) (f : Bool → A.obj) :
    Cheap F 0 r .bit A f 2 := by
  have t : Install.Depends (A.code ∘ f ∘ Format.bit.code.symm) 1 := by
    intro i
    exact ⟨Finset.univ, by rfl, fun x y he => by rw [funext (fun j => he j (Finset.mem_univ _))]⟩
  refine ⟨_, t.bnet F, ?_⟩
  change 1 + A.width + (1 + 34 * A.width) ≤ _
  nlinarith

private def coeff (h d : ℕ) (rem : Bool) : B (h + 2) :=
  ⟨if rem then 2 ^ (h + 1) % d else 2 ^ (h + 1) / d, by
    have he : 2 ^ (h + 1) < 2 ^ (h + 2) := Nat.pow_lt_pow_right (by decide) (by omega)
    split
    · exact (Nat.mod_le ..).trans_lt he
    · exact (Nat.div_le_self ..).trans_lt he⟩

private abbrev extent (h k : ℕ) := (h + 1) + k + (h + 2)
private abbrev enlarged (h k : ℕ) := Weighted (h + 1) k (h + 2)

private def init (S : Finset (B k)) (d : ℕ) (x : (GraphInput h k).obj) : (enlarged h k).obj :=
  (((join x.1.1 (dummyLabel S), join x.1.2 (dummyLabel S)), dummy h),
    join (fun i => if x.2 i then coeff h d false else 0)
      (fun i => if i.val < S.card then coeff h d true else 0))

private theorem init_val (S : Finset (B k)) (d : ℕ) (x : (GraphInput h k).obj) :
    Fin.val ∘ (init S d x).2 = weights S d x.2 := by
  funext i
  obtain ⟨i | i, rfl⟩ := (halves h).surjective i <;>
    simp only [init, weights, join, Function.comp_apply, Equiv.symm_apply_apply,
      Sum.elim_inl, Sum.elim_inr] <;> split <;> rfl

private theorem cheap_init (h k : ℕ) (S : Finset (B k)) (d : ℕ) :
    Cheap F h (extent h k) (GraphInput h k) (enlarged h k) (init S d) 20 := by
  let r := extent h k
  have ha : (Format.addr k).width ≤ r := by rw [Format.width_addr]; unfold r extent; omega
  have hz : (Format.addr (h + 2)).width ≤ r := by rw [Format.width_addr]; unfold r extent; omega
  have hw : (GraphInput h k).width ≤ 2 ^ h * (100 + r) ^ 2 := by
    rw [graph_width]
    apply Nat.mul_le_mul_left
    dsimp [r, extent]; ring_nf; omega
  have vec (A : Format) (ha : A.width ≤ r) : (Format.vec h A).width ≤ 2 ^ h * (100 + r) ^ 2 := by
    rw [Format.width_vec]; apply Nat.mul_le_mul_left; nlinarith
  have flag : (Format.vec (h + 1) .bit).width ≤ 2 ^ h * (100 + r) ^ 2 := by
    rw [Format.width_vec, Format.width_bit, mul_one, pow_succ]
    apply Nat.mul_le_mul_left; nlinarith
  have base := Cheap.id F hw
  have label := Cheap.const F hw (vec _ ha) (dummyLabel S)
  have add := cheap_join (h := h) F (.addr k) ha
  have left := (base.fst.fst.pair label).comp add
  have right := (base.fst.snd.pair label).comp add
  have graph := (left.pair right).pair (Cheap.const F hw flag (dummy h))
  have pick := cheap_from_bit F hz (fun b => if b then coeff h d false else 0)
  have real := base.snd.comp (Cheap.map _ (fun _ : B h => pick))
  have fill := Cheap.const F hw (vec _ hz) (fun i => if i.val < S.card then coeff h d true else 0)
  have nums := (real.pair fill).comp (cheap_join (h := h) F (.addr (h + 2)) hz)
  exact (graph.pair nums).mono (by decide)

private theorem cheap_one (r : ℕ) :
    Cheap F 0 r (.addr r) .bit (fun i => decide (i.val = 1)) 3 := by
  refine ⟨10 * r + 1, ?_, by rw [Format.width_addr, Format.width_bit]; ring_nf; omega⟩
  apply Circuit.of_dnet (.refl _) (.refl _) (Control.quotient_test F r 0 1)
  intro i
  simp only [Equiv.coe_refl, Function.comp_id, pow_zero, Nat.div_one]
  exact congrArg (fun j : B r => bits .bit (decide (j.val = 1))) (decode_addr r i).symm

private def finish (x : (enlarged h k).obj) (i : B h) : Bool :=
  decide ((x.2 (halves h (.inl i))).val = 1)

private theorem cheap_finish (h k : ℕ) :
    Cheap F h (extent h k) (enlarged h k) (.vec h .bit) finish 5 := by
  let A := Format.vec h (.addr (h + 2))
  have hw : (enlarged h k).width ≤ 2 ^ h * (100 + extent h k) ^ 2 := by
    rw [Format.width_pair, graph_width, Format.width_vec, Format.width_addr,
      ← mul_add, pow_succ, mul_assoc]
    apply Nat.mul_le_mul_left
    dsimp [extent]; ring_nf; omega
  have hv : A.width ≤ 2 ^ h * (100 + extent h k) ^ 2 := by
    rw [Format.width_vec, Format.width_addr]
    apply Nat.mul_le_mul_left
    dsimp [extent]; ring_nf; omega
  have extract := Cheap.project (A := enlarged h k) (D := A) F hw hv (f := fun x i => x.2 (halves h (.inl i)))
    (fun ij => Sum.inr (halves h (.inl ij.1), ij.2)) (fun _ _ => rfl)
  have test := (cheap_one F (h + 2)).widen (l := extent h k) (by unfold extent; omega)
  exact (extract.comp (Cheap.map _ (fun _ : B h => test))).mono (by decide)

private theorem recost {A D : Format} {f : A.obj → D.obj} {c : ℕ}
    (hf : Cheap F (h + 1) r A D f c) : Cheap F h r A D f (c + 1) := by
  obtain ⟨m, hm, hw⟩ := hf
  refine ⟨m, hm, hw.trans ?_⟩
  rw [pow_succ, pow_succ', mul_assoc]
  exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (by omega))

private theorem extent_cost {A D : Format} {f : A.obj → D.obj} {c : ℕ}
    (hf : Cheap F h (extent h k) A D f c) : Cheap F h (h + k) A D f (2 * c) := by
  obtain ⟨m, hm, hw⟩ := hf
  refine ⟨m, hm, hw.trans ?_⟩
  rw [pow_mul]
  apply Nat.mul_le_mul_left
  apply Nat.pow_le_pow_left
  dsimp [extent]; ring_nf; omega

theorem cheap_matching (h k : ℕ) (S : Finset (B k)) (d : ℕ) :
    Cheap F h (h + k) (GraphInput h k) (.vec h .bit)
      (fun x => matching S d x.1.1 x.1.2 x.2) 400 := by
  have hc := cheap_halve F (h + 1) k (h + 2)
  have it := recost F (hc.iterate (r := h + 1) (by omega))
  have t := ((cheap_init F h k S d).comp it).comp (cheap_finish F h k)
  convert (extent_cost F t).mono (d := 400) (by decide) using 1
  funext x i
  have hv := (halve_steps (init S d x) (h + 1)).2
  rw [init_val] at hv
  exact congrArg (fun y : B (h + 1) → ℕ => decide (y (halves h (.inl i)) = 1)) hv.symm

end Unification.OmegaNetworks.Compression.Coloring
end

section
/-!
# Circuits for the full edge colouring

Both halves of a bisection occupy one array. The circuit carries
only the two decision bits per edge around the recursive call. Each
level adds one bounded polynomial overhead to the total cost.
-/

namespace Unification.OmegaNetworks.Compression.Coloring

variable (F : Type) [Field F]

private abbrev Mask (h : ℕ) := Format.vec h .bit
private abbrev Flags (h : ℕ) := Format.pair (Mask h) (Mask h)
private abbrev Local (h : ℕ) := Format.pair (.pair .bit .bit) (.addr h)
private abbrev Final (h : ℕ) := Format.pair (Flags h) (Perm h)

private theorem cheap_combine (h d : ℕ) : Cheap F 0 h (Local h) (.addr h)
    (fun x => combine d x.1.1 x.1.2 x.2) 30 := by
  have hw : (Local h).width ≤ 2 ^ 0 * (100 + h) ^ 1 := by simp [Local]
  have hw' : (Format.addr h).width ≤ 2 ^ 0 * (100 + h) ^ 1 := by simp
  have inp := Cheap.id F hw
  let z : B h := ⟨(d - 1) % 2 ^ h, Nat.mod_lt _ (Nat.two_pow_pos h)⟩
  have fixed := Cheap.const F hw hw' z
  have add : Cheap F 0 h (.pair (.addr h) (.addr h)) (.addr h) (fun x => x.1 + x.2) 3 :=
    ⟨_, numeric_add F h, by simp only [Format.width_pair, Format.width_addr]; ring_nf; omega⟩
  have inc : Cheap F 0 h (.addr h) (.addr h) (fun x => x + 1) 3 :=
    ⟨_, numeric_inc F h, by simp only [Format.width_addr]; ring_nf; omega⟩
  have dbl := (inp.snd.pair inp.snd).comp add
  have c := (((dbl.comp inc).pair dbl).pair inp.fst.snd).comp (cheap_select F h)
  have t := ((fixed.pair c).pair inp.fst.fst).comp (cheap_select F h)
  convert t.mono (d := 30) (by decide) using 1
  funext ⟨⟨p, q⟩, j⟩
  change combine d p q j = if p then z else if q then j + j + 1 else j + j
  cases p <;> cases q <;> apply Fin.ext <;> simp [combine, z, Fin.add_def, two_mul]

private def collect (h d : ℕ) (x : (Final h).obj) (i : B h) : B h :=
  combine d (x.1.1 i) (x.1.2 i) (x.2 i)

private theorem cheap_collect (h d : ℕ) :
    Cheap F h h (Final h) (Perm h) (collect h d) 32 := by
  have hw : (Final h).width ≤ 2 ^ h * (100 + h) ^ 1 := by
    simp only [Format.width_pair, Format.width_vec, Format.width_addr,
      pow_one, ← mul_add]
    rw [Format.width_bit]
    gcongr
    omega
  have inp := Cheap.id F hw
  have args := (inp.fst.zip.pair inp.snd).zip
  exact (args.comp (Cheap.map _ (fun _ : B h => cheap_combine F h d))).mono (by decide)

private theorem cheap_rest : Cheap F 0 0 (.pair .bit .bit) .bit
    (fun x => x.1 && !x.2) 1 := by
  have h := DNet.table F (.pair .bit .bit) .bit (fun x => x.1 && !x.2) (by decide)
  exact ⟨1, Circuit.of_dnet (.refl _) (.refl _) h (by intro x; rfl), by simp⟩

private theorem cheap_double (k : ℕ) : Cheap F 0 k (.pair (.addr k) .bit) (.addr (k + 1))
    (fun x => double x.1 x.2) 3 :=
  ⟨_, numeric_double F k, by
    rw [Format.width_pair, Format.width_addr, Format.width_addr, Format.width_bit]; ring_nf; omega⟩

private noncomputable def prepare (h k : ℕ) (S : Finset (B k)) (d : ℕ)
    (x : (GraphInput h k).obj) : (Flags h).obj × (GraphInput h (k + 1)).obj :=
  let y := retired S d x.1.1 x.1.2 x.2
  let a := rest x.2 y
  let b := split x.1.1 x.1.2 a
  ((y, b), (nextEnd x.1.1 b, nextEnd x.1.2 b), a)

private theorem width_input (h k : ℕ) : (GraphInput h k).width ≤ 2 ^ h * (100 + (h + k)) ^ 2 := by
  rw [graph_width]
  gcongr
  ring_nf
  omega

private theorem cheap_prepare (h k : ℕ) (S : Finset (B k)) (d : ℕ) :
    Cheap F h (h + k) (GraphInput h k) (.pair (Flags h) (GraphInput h (k + 1)))
      (prepare h k S d) 415 := by
  have hw := width_input h k
  have mask : (Mask h).width ≤ 2 ^ h * (100 + (h + k)) ^ 2 := by
    rw [Format.width_vec, Format.width_bit]
    gcongr
    ring_nf
    omega
  have inp := Cheap.id F hw
  have y : Cheap F h (h + k) (GraphInput h k) (Mask h)
      (fun x => retired S d x.1.1 x.1.2 x.2) 400 := by
    by_cases he : d % 2 = 0
    · simp only [retired, he, ite_true]
      exact (Cheap.const F hw mask (fun _ => false)).mono (by decide)
    · simp only [retired, he, ite_false]
      exact cheap_matching F h k S d
  have a := ((inp.snd.pair y).zip).comp
    (Cheap.map _ (fun _ : B h => (cheap_rest F).widen (l := h + k) (by omega)))
  have b := (inp.fst.pair a).comp (cheap_split F h k)
  have ext := Cheap.map _ (fun _ : B h => (cheap_double F k).widen (l := h + k) (by omega))
  have left := ((inp.fst.fst.pair b).zip).comp ext
  have right := ((inp.fst.snd.pair b).zip).comp ext
  exact ((y.pair b).pair ((left.pair right).pair a)).mono (by decide)

private theorem recurse_cost (fuel h k K : ℕ) (hk : h + k + fuel ≤ K) (S : Finset (B k)) (d : ℕ) :
    ∃ m, Circuit F (GraphInput h k) (Perm h) (fun x => recurse fuel S d x.1.1 x.1.2 x.2) m ∧
      (GraphInput h k).width + (Perm h).width + m ≤ (2 * fuel + 1) * (2 ^ h * (100 + K) ^ 415) := by
  induction fuel generalizing k d with
  | zero =>
    have ho : (Perm h).width ≤ 2 ^ h * (100 + (h + k)) ^ 2 := by
      rw [Format.width_vec, Format.width_addr]
      gcongr
      ring_nf
      omega
    have c := Cheap.const F (width_input h k) ho (fun _ => 0)
    obtain ⟨m, hm, le⟩ := (c.widen (l := K) (by omega)).mono (d := 415) (by decide)
    exact ⟨m, hm, by simpa only [mul_zero, zero_add, one_mul] using le⟩
  | succ n ih =>
    obtain ⟨a, ha, la⟩ := (cheap_prepare F h k S d).widen (l := K) (by omega)
    obtain ⟨b, hb, lb⟩ := ih (k + 1) (by omega) (enlarge S) (d / 2)
    obtain ⟨c, hc, lc⟩ := ((cheap_collect F h d).widen (l := K) (by omega)).mono
      (d := 415) (by decide)
    have net := (ha.comp ((Circuit.id F (Flags h)).par hb)).comp hc
    refine ⟨a + ((Flags h).width + b) + c, ?_, ?_⟩
    · simp only [recurse]
      exact net
    · rw [Format.width_pair (Flags h) _] at la
      rw [show 2 * (n + 1) + 1 = (2 * n + 1) + 2 by omega, add_mul]
      omega

private theorem total_cost (h k c d : ℕ) (le : 2 + 2 * c ≤ d) :
    (2 * (h + 1) + 1) * (2 ^ h * (100 + (h + k + (h + 1))) ^ c) ≤ 2 ^ h * (100 + (h + k)) ^ d := by
  let x := 100 + (h + k)
  have ha : 100 + (h + k + (h + 1)) ≤ x ^ 2 := by unfold x; ring_nf; omega
  have hb : 2 * (h + 1) + 1 ≤ x ^ 2 := by unfold x; ring_nf; omega
  have hx : 0 < x := by omega
  calc
    _ ≤ x ^ 2 * (2 ^ h * (x ^ 2) ^ c) := Nat.mul_le_mul hb (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left ha _))
    _ = 2 ^ h * x ^ (2 + 2 * c) := by rw [pow_add, pow_mul, mul_left_comm]
    _ ≤ 2 ^ h * x ^ d := Nat.mul_le_mul_left (2 ^ h) (Nat.pow_le_pow_right hx le)

theorem cheap_colours (h k : ℕ) (S : Finset (B k)) (d : ℕ) :
    Cheap F h (h + k) (GraphInput h k) (Perm h)
      (fun x => colours S d x.1.1 x.1.2 x.2) 860 := by
  obtain ⟨m, hm, hc⟩ := recurse_cost F (h + 1) h k (h + k + (h + 1)) le_rfl S d
  refine ⟨m, hm, hc.trans ?_⟩
  exact total_cost h k 415 860 (by decide)

end Unification.OmegaNetworks.Compression.Coloring
end

section
/-!
# Cost of the three permutation controllers

Fixed chart tables are read in parallel. A colour determines an offset
in a fiber. Two permutation inversions and two more reads suffice to
construct all three factor lists.
-/

namespace Unification.OmegaNetworks.Compression.Coloring

private theorem cheap_add (F : Type) [Field F] (h : ℕ) :
    Cheap F 0 h (.pair (.addr h) (.addr h)) (.addr h) (fun x => x.1 + x.2) 4 := by
  refine ⟨_, numeric_add F h, ?_⟩
  simp only [Format.width_pair, Format.width_addr]
  ring_nf
  omega

namespace Chart

variable (F : Type) [Field F] {h : ℕ} (p : Chart h)

private theorem width_perm : (Perm h).width ≤ 2 ^ h * (100 + h) ^ 1 := by
  simp [Perm]

private theorem width_mask : (Format.vec h .bit).width ≤ 2 ^ h * (100 + h) ^ 1 := by
  rw [Format.width_vec, Format.width_bit, pow_one]
  exact Nat.mul_le_mul_left _ (by omega)

private theorem read_table (h : ℕ) : Cheap F h h (.pair (Perm h) (Perm h)) (Perm h)
    (fun x => x.1 ∘ x.2) 8 :=
  Cheap.lookup F h h (.addr h) le_rfl (by rw [Format.width_addr])

private theorem route_cheap {b c : (Perm h).obj → (Perm h).obj} {n : ℕ}
    (hb : Cheap F h h (Perm h) (Perm h) b n) (hc : Cheap F h h (Perm h) (Perm h) c n) :
    Cheap F h h (Perm h) (Perm h) (fun y => p.route (b y) (c y)) (n + 20) := by
  have add := Cheap.map _ (fun _ : B h => cheap_add F h)
  have pos := ((hb.pair hc).zip).comp add
  have table := Cheap.const F (width_perm (h := h)) width_perm p.location
  have self := Cheap.const F (width_perm (h := h)) width_perm id
  have mask := Cheap.const F (width_perm (h := h)) width_mask p.mask
  have get := (table.pair pos).comp (read_table F h)
  have data := ((get.pair self).zip.pair mask).zip
  exact (data.comp (Cheap.map _ (fun _ : B h => cheap_select F h))).mono (by omega)

private theorem twice_height (h n m : ℕ) (hm : m = 2 * n) : (100 + (h + h)) ^ n ≤ (100 + h) ^ m := by
  rw [hm, pow_mul]
  exact Nat.pow_le_pow_left (by ring_nf; omega) n

set_option maxHeartbeats 800000 in
theorem run_cheap (inv : (B h → B h) → (B h → B h))
    (hi : Cheap F h h (Perm h) (Perm h) inv 100)
    (hl : Cheap F h (h + h) (GraphInput h h) (Perm h)
      (fun x => colours p.support p.degree x.1.1 x.1.2 x.2) 860) :
    Cheap F h h (Perm h) (.pair (Perm h) (.pair (Perm h) (Perm h))) (p.run inv) 1800 := by
  have cheapLabel : Cheap F h h (GraphInput h h) (Perm h)
      (fun x => colours p.support p.degree x.1.1 x.1.2 x.2) 1720 := by
    obtain ⟨m, hm, hc⟩ := hl
    refine ⟨m, hm, hc.trans (Nat.mul_le_mul_left _ ?_)⟩
    exact twice_height h 860 1720 rfl
  have y := Cheap.id F (width_perm (h := h))
  have mask := Cheap.const F (width_perm (h := h)) width_mask p.mask
  have a := Cheap.const F (width_perm (h := h)) width_perm p.base
  have b := (a.pair y).comp (read_table F h)
  have c : Cheap F h h (Perm h) (Perm h) p.label 1721 :=
    ((a.pair b).pair mask).comp cheapLabel
  have L := route_cheap F p (a.mono (d := 1721) (by decide)) c
  have R := route_cheap F p (b.mono (d := 1721) (by decide)) c
  have u := (y.pair (R.comp hi)).comp (read_table F h)
  have v := (R.pair (L.comp hi)).comp (read_table F h)
  exact (u.pair (v.pair L)).mono (by decide)

end Chart

theorem factors (F : Type) [Field F] : Factors F 1800 := by
  intro h X C A D _ _ _ _ s e
  obtain ⟨inv, hcost, hi⟩ := cheap_inverse F h
  obtain ⟨p, hp⟩ := chart_exists h X C A D s e inv hi
  exact ⟨p.run inv, p.run_cheap F inv hcost (cheap_colours F h h p.support p.degree), hp⟩

end Unification.OmegaNetworks.Compression.Coloring
end
