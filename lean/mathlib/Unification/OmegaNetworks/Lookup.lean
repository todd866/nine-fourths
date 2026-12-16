-- SPDX-License-Identifier: Apache-2.0
-- Adapted to the local network namespace and list estimates.
import Unification.OmegaNetworks.Array
import Mathlib.Data.Finset.Sort

/-!
# Batched lookup from a sorting bound

Sorting queries with dictionary entries lets a scan serve all queries in a
batch. Substituting these networks bounds the cost of a power of a wide network.

## Trivalent realization of arbitrary tables

Give the table one enable bit. Splitting on the next address bit enables
exactly one of two subtables, while a disabled subtable contributes the
factor one. Copying the remaining bits costs their width at each split.
-/

namespace Unification.OmegaNetworks
namespace Net

variable {F : Type} [Field F]

/-- A pair of identical bundles with no inputs. -/
theorem cup (F : Type) [Field F] (a : Wire) :
    Net F .unit (.pair a a) (fun _ y => if y.1 = y.2 then 1 else 0) (wd a) := by
  induction a with
  | bit => exact .table _ _ _ (by decide)
  | unit => exact (Net.empty (F := F)).post (.unit _)
  | pair a b ha hb =>
    simpa only [wd, Prod.ext_iff, ite_and, ite_mul, one_mul, zero_mul] using
      ((ha.par hb).pre (.unit' _)).post (.middle a b a b)

/-- Turn some inputs into outputs, paying for a pairwise equality test
on the corresponding bits. -/
theorem curry {a b : Wire} {k : Val a → Val b → F} {m : ℕ}
    (h : Net F (.pair a b) .unit (fun x _ => k x.1 x.2) m) :
    Net F a b k (m + wd b) := by
  have g := ((h.par (cup F b)).pre (.unit' _)).post ((Rewire.unit' _).comp (.swap _ _))
  simpa only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    using g.trace

/-- The additive width term pays for copying the unprocessed address bits. -/
private def Enabled (F : Type) [Field F] (a : Wire) : Prop :=
  ∀ k : Val a → F, ∃ m, Net F (.pair .bit a) .unit (fun x _ => if x.1 then k x.2 else 1) m ∧
    m + wd a + 5 ≤ 6 * 2 ^ wd a

private theorem enabled_bit {a : Wire} (h : Enabled F a) : Enabled F (.pair .bit a) := by
  intro k
  obtain ⟨m, lo, hm⟩ := h (fun x => k (false, x))
  obtain ⟨n, hi, hn⟩ := h (fun x => k (true, x))
  have zero := DNet.table F (.pair .bit .bit) .bit (fun x => x.1 && !x.2) (by decide)
  have one := DNet.table F (.pair .bit .bit) .bit (fun x => x.1 && x.2) (by decide)
  obtain ⟨v, hv, split⟩ :=
    (((zero.pair one).par (DNet.dup F a)).pre (.assoc' .bit .bit a)).post (.middle .bit .bit a a)
  refine ⟨v + (m + n), ?_, ?_⟩
  · have H := (split.comp (lo.par hi)).post (.unit' _)
    simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true] at H
    convert H using 1
    funext ⟨b, c, x⟩ y
    cases b <;> cases c <;> simp
  · simp only [wd, pow_add, pow_one] at hv ⊢
    omega

private theorem enabled_extend (a : Wire) {b : Wire} (h : Enabled F b) :
    Enabled F (.pair a b) := by
  induction a generalizing b with
  | bit => exact enabled_bit h
  | unit =>
    intro k
    obtain ⟨m, H, hm⟩ := h (fun x => k ((), x))
    exact ⟨m, H.pre ((Rewire.id _).par ((Rewire.swap _ _).comp (.unit _))),
      by simpa only [wd, Nat.zero_add] using hm⟩
  | pair a c ha hc =>
    intro k
    obtain ⟨m, H, hm⟩ := ha (hc h) (fun x => k ((x.1, x.2.1), x.2.2))
    exact ⟨m, H.pre ((Rewire.id _).par (.assoc _ _ _)),
      by simpa only [wd, Nat.add_assoc] using hm⟩

private theorem dense_weight (a : Wire) (k : Val a → F) :
    ∃ m, Net F a .unit (fun x _ => k x) m ∧ m ≤ 6 * 2 ^ wd a := by
  have base : Enabled F .unit := fun _ => ⟨1, .table _ _ _ (by decide), by decide⟩
  obtain ⟨m, H, hm⟩ := enabled_extend a base (fun x => k x.1)
  have pin := DNet.table F .unit .bit (fun _ => true) (by decide)
  obtain ⟨v, hv, G⟩ := (pin.par (DNet.id F a)).pre ((Rewire.unit' a).comp (.swap _ _))
  refine ⟨v + m, ?_, by simp only [wd, Nat.add_zero] at hm; omega⟩
  simpa only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true] using
    G.comp (H.pre ((Rewire.id _).par (.unit' _)))

/-- Any table on `r` exterior bits needs at most `8 * 2 ^ r` trivalent vertices. -/
theorem dense (a b : Wire) (k : Val a → Val b → F) :
    ∃ m, Net F a b k m ∧ m ≤ 8 * 2 ^ (wd a + wd b) := by
  obtain ⟨m, H, hm⟩ := dense_weight (.pair a b) (fun x => k x.1 x.2)
  refine ⟨m + wd b, H.curry, ?_⟩
  have := Nat.lt_two_pow_self (n := wd a + wd b)
  simp only [wd] at hm
  omega

end Net
end Unification.OmegaNetworks

/-!
# Sorting dictionary and query records

A dictionary row has its marker set and carries a count as payload. A query
row has zero padding. At a given key, all its queries precede the unique
dictionary row. The sorting hypothesis below concerns only inputs of this
form and requires the complete ordered output.
-/

namespace Unification.OmegaNetworks.Lookup

abbrev count (a : Wire) := word (wd a + 1)
abbrev row (a : Wire) := Wire.pair a (.pair .bit (count a))
abbrev state (a : Wire) := Wire.pair .bit (count a)

def zero : (n : ℕ) → Val (word n)
  | 0 => ()
  | n + 1 => (false, zero n)

def inc : (n : ℕ) → Val (word n) → Val (word n)
  | 0, _ => ()
  | n + 1, x => (!x.1, if x.1 then inc n x.2 else x.2)

def value : (n : ℕ) → Val (word n) → ℕ
  | 0, _ => 0
  | n + 1, x => x.1.toNat + 2 * value n x.2

def bits (n k : ℕ) : Val (word n) := (inc n)^[k] (zero n)

def step (a : Wire) (s : Val (state a)) (r : Val (row a)) : Val (state a) :=
  if r.2.1 then (s.1 && decide (s.2 = r.2.2), zero _) else (s.1, inc _ s.2)

def scan (a : Wire) (l : ℕ) (x : Val (tree l (row a))) : Bool :=
  ((flatten l x).foldl (step a) (true, zero _)).1

def query (a : Wire) (x : Val a) : Val (row a) := (x, false, zero _)

def queries (a : Wire) : (l : ℕ) → Val (tree l a) → Val (tree l (row a))
  | 0, x => query a x
  | l + 1, x => (queries a l x.1, queries a l x.2)

def dict (a : Wire) :
    (l : ℕ) → Val (tree l a) → Val (tree l (count a)) → Val (tree l (row a))
  | 0, z, c => (z, true, c)
  | l + 1, z, c => (dict a l z.1 c.1, dict a l z.2 c.2)

def group (a : Wire) (xs : List (Val a)) (r : Val (row a)) : List (Val (row a)) :=
  List.replicate (xs.count r.1) (query a r.1) ++ [r]

/-- The ordinary-width sorting bound restricted to dictionary and query rows.
The keys enumerate all addresses once in key order. The second sort key is
the dictionary marker. Identical query rows require no tie breaking. -/
def Sorting (F : Type) [Field F] (p : ℝ) : Prop :=
  ∃ C : ℝ, ∀ a : Wire, let t := wd a
    ∃ (keys : Val (tree t a))
      (sort : Val (tree (t + 1) (row a)) → Val (tree (t + 1) (row a))) (m : ℕ),
      (flatten t keys).Nodup ∧ (∀ z : Val a, z ∈ flatten t keys) ∧
      DNet F (tree (t + 1) (row a)) (tree (t + 1) (row a)) sort m ∧
      (m : ℝ) ≤ C * (2 : ℝ) ^ t * (1 + (t : ℝ)) ^ p ∧
      ∀ (x : Val (tree t a)) (c : Val (tree t (count a))),
        flatten (t + 1) (sort (queries a t x, dict a t keys c)) =
          (flatten t (dict a t keys c)).flatMap (group a (flatten t x))

end Unification.OmegaNetworks.Lookup

/-!
# Binary counts

The first bit is least significant. Ripple carry and the unary field
weights both use a number of vertices linear in the number of bits.
-/

namespace Unification.OmegaNetworks

/-- Join one output bundle to an input without charging for identity gates
on the untouched exterior bundles. -/
theorem DNet.plug {F : Type} [Field F] {a b c d e : Wire} {m n : ℕ}
    {f : Val a → Val (.pair b c)} {g : Val (.pair c d) → Val e}
    (h : DNet F a (.pair b c) f m) (k : DNet F (.pair c d) e g n) :
    DNet F (.pair a d) (.pair b e) (fun x => ((f x.1).1, g ((f x.1).2, x.2))) (m + n) := by
  obtain ⟨v, hv, h⟩ := h
  obtain ⟨w, hw, k⟩ := k
  refine ⟨_, Nat.add_le_add hv hw, ?_⟩
  have rin := (Rewire.assoc a d c).comp ((Rewire.id a).par (Rewire.swap d c))
  have rout := ((Rewire.assoc b e c).comp
    ((Rewire.id b).par (Rewire.swap e c))).comp (Rewire.assoc' b c e)
  have ht := (((h.par k).pre rin).post rout).trace
  convert ht using 1
  funext x y
  simp only [Prod.ext_iff, ite_and, ite_mul, one_mul, zero_mul]
  by_cases he : (f x.1).1 = y.1 <;> simp [he]

namespace Lookup

private theorem value_zero (n : ℕ) : value n (zero n) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [value, zero, ih]

private theorem value_inc (n : ℕ) (x : Val (word n)) (h : value n x + 1 < 2 ^ n) :
    value n (inc n x) = value n x + 1 := by
  induction n with
  | zero => simp [value] at h
  | succ n ih =>
    obtain ⟨b, y⟩ := x
    cases b
    · simp [inc, value, Nat.add_comm]
    · have hy : value n y + 1 < 2 ^ n := by
        simp [value, pow_succ] at h
        omega
      simp [inc, value, ih y hy]
      omega

theorem value_bits {n k : ℕ} (h : k < 2 ^ n) : value n (bits n k) = k := by
  induction k with
  | zero => exact value_zero n
  | succ k ih =>
    have he := ih (by omega)
    rw [bits, Function.iterate_succ_apply', ← bits, value_inc _ _ (by omega), he]

variable (F : Type) [Field F]

private theorem carry_net (n : ℕ) :
    DNet F (.pair .bit (word n)) (word n)
      (fun x => if x.1 then inc n x.2 else x.2) (4 * n + 1) := by
  induction n with
  | zero => exact DNet.table F _ _ _ (by decide)
  | succ n ih =>
    have sum := DNet.table F (.pair .bit .bit) .bit
      (fun x => if x.1 then !x.2 else x.2) (by decide)
    have carry := DNet.table F (.pair .bit .bit) .bit (fun x => x.1 && x.2) (by decide)
    have h := ((sum.pair carry).plug ih).pre (Rewire.assoc' .bit .bit (word n))
    convert h.mono (n := 4 * (n + 1) + 1) (by simp only [wd]; omega) using 1
    funext ⟨c, b, x⟩
    cases c <;> cases b <;> rfl

theorem inc_net (n : ℕ) : DNet F (word n) (word n) (inc n) (100 * (1 + n)) := by
  cases n with
  | zero => exact (DNet.table F _ _ _ (by decide)).mono (by decide)
  | succ n =>
    have h := DNet.table F .bit (.pair .bit .bit) (fun b => (!b, b)) (by decide)
    exact (h.plug (carry_net F n)).mono (by omega)

theorem weight_net (n : ℕ) (z : F) :
    Net F .unit (word n) (fun _ y => z ^ value n y) n := by
  induction n generalizing z with
  | zero => simpa [value] using (Net.empty (F := F))
  | succ n ih =>
    have h := Net.table (F := F) .unit .bit (fun _ b => z ^ b.toNat) (by decide)
    have hh := (h.par (ih (z ^ 2))).pre (Rewire.unit' .unit)
    simpa [value, pow_add, pow_mul, Nat.add_comm] using hh

end Lookup
end Unification.OmegaNetworks

namespace Unification.OmegaNetworks.Lookup

/-- The ordinary-width tagged permutation estimate. -/
def ShortTag (F : Type) [Field F] (p : ℝ) : Prop :=
  ∃ C : ℝ, ∀ w : ℕ, 1 ≤ w → ∃ v : ℕ,
    Net F (Tagged.inputs w (word w)) .unit (Tagged.tag F w (word w)) v ∧
    (v : ℝ) ≤ C * (2 : ℝ) ^ w * (w : ℝ) ^ p

end Unification.OmegaNetworks.Lookup

section
/-! # Grouping the queries gives a sorted permutation of the input rows -/

namespace Unification.OmegaNetworks.Lookup

private theorem flatten_queries (a : Wire) (l : ℕ) (x : Val (tree l a)) :
    flatten l (queries a l x) = (flatten l x).map (query a) := by
  induction l with
  | zero => rfl
  | succ l ih => simp [flatten, queries, ih]

private theorem dict_keys (a : Wire) (l : ℕ) (z : Val (tree l a))
    (c : Val (tree l (count a))) :
    (flatten l (dict a l z c)).map Prod.fst = flatten l z := by
  induction l with
  | zero => rfl
  | succ l ih => simp [flatten, dict, ih]

private theorem dict_marker (a : Wire) (l : ℕ) (z : Val (tree l a))
    (c : Val (tree l (count a))) (r : Val (row a))
    (hr : r ∈ flatten l (dict a l z c)) : r.2.1 = true := by
  induction l with
  | zero => rw [List.mem_singleton.mp hr]; rfl
  | succ l ih =>
    rcases List.mem_append.mp hr with hr | hr
    · exact ih _ _ hr
    · exact ih _ _ hr

private theorem perm_repeats (a : Wire) (xs zs : List (Val a)) (hn : zs.Nodup)
    (hall : ∀ y, y ∈ zs) :
    (zs.flatMap fun y => List.replicate (xs.count y) y).Perm xs := by
  apply List.perm_iff_count.mpr
  intro y
  rw [List.count_flatMap, ← List.sum_toFinset _ hn]
  simp [List.count_replicate, hall]

theorem group_perm (a : Wire) (l : ℕ) (x z : Val (tree l a)) (c : Val (tree l (count a)))
    (hn : (flatten l z).Nodup) (hall : ∀ y : Val a, y ∈ flatten l z) :
    ((flatten l (dict a l z c)).flatMap (group a (flatten l x))).Perm
      (flatten (l + 1) (a := row a) (queries a l x, dict a l z c)) := by
  let rs := flatten l (dict a l z c)
  let xs := flatten l x
  have h := (perm_repeats a xs (flatten l z) hn hall).map (query a)
  rw [← dict_keys a l z c, List.map_flatMap, List.flatMap_map] at h
  simp only [List.map_replicate] at h
  have p := List.flatMap_append_perm rs (fun r => List.replicate (xs.count r.1) (query a r.1))
    (fun r => [r])
  rw [flatten, flatten_queries]
  exact p.symm.trans (h.append (by simp [rs]))

private theorem key_eq (a : Wire) {xs : List (Val a)} {r q : Val (row a)}
    (h : q ∈ group a xs r) : q.1 = r.1 := by
  rcases List.mem_append.mp h with h | h
  · rw [List.eq_of_mem_replicate h]; rfl
  · rw [List.mem_singleton.mp h]

theorem group_sorted (a : Wire) [LinearOrder (Val a)] (l : ℕ) (x z : Val (tree l a))
    (c : Val (tree l (count a))) (R : Val (row a) → Val (row a) → Prop)
    (hr : ∀ i, R i i) (hq : ∀ y u, R (query a y) (y, true, u))
    (hkey : ∀ i j, i.1 < j.1 → R i j) (hs : (flatten l z).Pairwise (· < ·)) :
    ((flatten l (dict a l z c)).flatMap (group a (flatten l x))).Pairwise R := by
  refine List.pairwise_flatMap.mpr ⟨?_, ?_⟩
  · intro r hm
    have he := dict_marker a l z c r hm
    refine List.pairwise_append.mpr ⟨List.pairwise_replicate.mpr (.inr (hr _)), by simp, ?_⟩
    intro q hq' d hd
    rw [List.eq_of_mem_replicate hq', List.mem_singleton.mp hd]
    simpa only [← he, Prod.eta] using hq r.1 r.2.2
  · rw [← dict_keys a l z c, List.pairwise_map] at hs
    refine hs.imp fun h i hi j hj => hkey i j ?_
    rw [key_eq a hi, key_eq a hj]
    exact h

end Unification.OmegaNetworks.Lookup
end

section
/-!
# Scanning dictionary rows

Two adjacent blocks share only a counter and a validity bit. Joining their
networks along those wires avoids copying either block of rows.
-/

namespace Unification.OmegaNetworks.Lookup

variable (F : Type) [Field F]

theorem const_net (a : Wire) (x : Val a) : DNet F .unit a (fun _ => x) (wd a) := by
  induction a with
  | unit => exact DNet.id F .unit
  | bit => exact DNet.table F _ _ _ (by decide)
  | pair a b ha hb => exact ((ha x.1).par (hb x.2)).pre (.unit' .unit)

theorem eq_net (n : ℕ) :
    DNet F (.pair (word n) (word n)) .bit (fun x => decide (x.1 = x.2)) (2 * n + 1) := by
  induction n with
  | zero => exact DNet.table F _ _ _ (by decide)
  | succ n ih =>
    have head := DNet.table F (.pair .bit .bit) .bit (fun x => decide (x.1 = x.2)) (by decide)
    have both := DNet.table F (.pair .bit .bit) .bit (fun x => x.1 && x.2) (by decide)
    have h := ((head.par ih).pre (.middle .bit (word n) .bit (word n))).comp both
    exact h.mono (n := 2 * (n + 1) + 1) (by omega)

private theorem step_net (a : Wire) :
    DNet F (.pair (state a) (row a)) (state a) (fun x => step a x.1 x.2)
      (500 * (1 + wd a)) := by
  have old := DNet.fst F (state a) (row a)
  have payload := (DNet.snd F (state a) (row a)).comp (DNet.snd F a (state a))
  have flag := DNet.fst F .bit (count a)
  have counter := DNet.snd F .bit (count a)
  have check := ((old.comp counter).pair (payload.comp counter)).comp (eq_net F (wd a + 1))
  have both := DNet.table F (.pair .bit .bit) .bit (fun x => x.1 && x.2) (by decide)
  have reset := (DNet.discard F (.pair (state a) (row a))).comp
    (const_net F (count a) (zero _))
  have yes := (((old.comp flag).pair check).comp both).pair reset
  have no := old.comp ((DNet.id F .bit).par (inc_net F (wd a + 1)))
  have h := ((yes.pair no).pair (payload.comp flag)).comp (selectWord F (wd a + 2))
  exact h.mono (by simp only [wd, wd_word]; omega)

theorem fold_net {a s : Wire} {f : Val s → Val a → Val s} {m : ℕ}
    (h : DNet F (.pair s a) s (fun x => f x.1 x.2) m) (l : ℕ) :
    DNet F (.pair s (tree l a)) s (fun x => (flatten l x.2).foldl f x.1) (2 ^ l * m) := by
  induction l with
  | zero => simpa [flatten] using h
  | succ l ih =>
    have left := ih.post ((Rewire.unit' s).comp (.swap _ _))
    have h' := ((left.plug ih).pre (.assoc' _ _ _)).post ((Rewire.swap _ _).comp (.unit _))
    simpa only [flatten, List.foldl_append, pow_succ, mul_two, add_mul] using h'

theorem scan_net (a : Wire) (l : ℕ) :
    DNet F (tree l (row a)) .bit (scan a l) (1000 * 2 ^ l * (1 + wd a)) := by
  have start := const_net F (state a) (true, zero _)
  have seed := (start.par (DNet.id F (tree l (row a)))).pre
    ((Rewire.unit' _).comp (.swap _ _))
  have h := (seed.comp (fold_net F (step_net F a) l)).comp (DNet.fst F .bit (count a))
  apply h.mono
  simp only [wd_tree, wd, wd_word]
  have hp : 1 ≤ 2 ^ l := Nat.one_le_pow _ _ (by decide)
  nlinarith [Nat.mul_le_mul_right (wd a) hp]

end Unification.OmegaNetworks.Lookup
end

/-!
# Ordering the dictionary and query rows

Read a key's wire positions in a fixed order. After the key comes the
dictionary marker, then the count payload. The marker places every query
before the dictionary row for that same key.
-/

noncomputable section
namespace Unification.OmegaNetworks.Lookup

private theorem key_encoding (a : Wire) :
    ∃ f, Rewire a (word (wd a)) f ∧ Function.Injective f :=
  Rewire.exists_of_width (wd_word _).symm

abbrev keyOrder (a : Wire) : LinearOrder (Val a) :=
  LinearOrder.lift' (key_encoding a).choose (key_encoding a).choose_spec.2

abbrev rowOrder (a : Wire) : LinearOrder (Val (row a)) :=
  @Prod.Lex.instLinearOrder _ _ (keyOrder a) (wordOrder (wd a + 2))

theorem row_key (a : Wire) (i j : Val (row a)) (h : (keyOrder a).lt i.1 j.1) :
    (rowOrder a).le i j := by
  exact (@Prod.Lex.toLex_le_toLex _ _ (keyOrder a).toLT (wordOrder (wd a + 2)).toLE i j).mpr (.inl h)

theorem row_query (a : Wire) (y : Val a) (u : Val (count a)) :
    (rowOrder a).le (query a y) (y, true, u) := by
  refine (@Prod.Lex.toLex_le_toLex _ _ (keyOrder a).toLT (wordOrder (wd a + 2)).toLE
    (query a y) (y, true, u)).mpr (.inr ⟨rfl, ?_⟩)
  exact (@Prod.Lex.toLex_le_toLex _ _ _ (wordOrder (wd a + 1)).toLE
    (false, zero (wd a + 1)) (true, u)).mpr (.inl (show false < true by decide))

theorem row_compare (F : Type) [Field F] (a : Wire) :
    letI := rowOrder a
    DNet F (.pair (row a) (row a)) .bit (fun x => decide (x.1 < x.2))
      (10000 * (wd a + 1)) := by
  let _ := keyOrder a
  let _ := wordOrder (wd a + 2)
  have h := (key_encoding a).choose_spec.1
  have keys : DNet F (.pair a a) .bit (fun x => decide (x.1 < x.2)) (100 * (wd a + 1)) :=
    (compare_lt F (wd a)).pre (h.par h)
  exact (Tagged.lex_compare keys (compare_lt F (wd a + 2))).mono (by omega)

end Unification.OmegaNetworks.Lookup
end

section
/-!
# From tagged permutations to sorting dictionary and query rows

At height `w=t+1` the payload has exactly `2w` bits. A sort on whole
rows suffices since the query payloads are all zero and the dictionary
has only one row for each address.
-/

namespace Unification.OmegaNetworks.Lookup

private theorem card_val (a : Wire) : Fintype.card (Val a) = 2 ^ wd a := by
  induction a with
  | bit => exact Fintype.card_bool
  | unit => exact Fintype.card_unit
  | pair a b ha hb => simp [Val, wd, pow_add, ha, hb]

theorem as_tree {a : Wire} (l : ℕ) (xs : List (Val a)) (h : xs.length = 2 ^ l) :
    ∃ x : Val (tree l a), flatten l x = xs := by
  induction l generalizing xs with
  | zero =>
    obtain ⟨y, rfl⟩ := List.length_eq_one_iff.mp h
    exact ⟨y, rfl⟩
  | succ l ih =>
    rw [pow_succ] at h
    obtain ⟨x, hx⟩ := ih (xs.take (2 ^ l)) (by rw [List.length_take, h]; omega)
    obtain ⟨y, hy⟩ := ih (xs.drop (2 ^ l)) (by rw [List.length_drop, h]; omega)
    exact ⟨(x, y), by simp [flatten, hx, hy]⟩

theorem ordered_keys (a : Wire) [LinearOrder (Val a)] :
    ∃ z : Val (tree (wd a) a), (flatten (wd a) z).Nodup ∧
      (∀ y : Val a, y ∈ flatten (wd a) z) ∧ (flatten (wd a) z).Pairwise (· < ·) := by
  let s : Finset (Val a) := Finset.univ
  obtain ⟨z, hz⟩ := as_tree (wd a) (s.sort (· ≤ ·)) (by simp [s, card_val])
  refine ⟨z, ?_⟩
  rw [hz]
  exact ⟨s.sort_nodup _, by simp [s], s.sortedLT_sort.pairwise⟩

theorem sort_dict (a : Wire) [LinearOrder (Val a)] [L : LinearOrder (Val (row a))]
    (hq : ∀ y u, L.le (query a y) (y, true, u)) (hk : ∀ i j : Val (row a), i.1 < j.1 → L.le i j) :
    ∃ z : Val (tree (wd a) a), (flatten (wd a) z).Nodup ∧
      (∀ y : Val a, y ∈ flatten (wd a) z) ∧ ∀ x c,
      flatten (wd a + 1) (sortTree (a := row a) (wd a + 1) (queries a (wd a) x, dict a (wd a) z c)) =
        (flatten (wd a) (dict a (wd a) z c)).flatMap (group a (flatten (wd a) x)) := by
  obtain ⟨z, hn, hall, hs⟩ := ordered_keys a
  refine ⟨z, hn, hall, fun x c => ?_⟩
  have g := group_sorted a (wd a) x z c L.le L.le_refl hq hk hs
  let input : Val (tree (wd a + 1) (row a)) := (queries a (wd a) x, dict a (wd a) z c)
  exact List.Perm.eq_of_pairwise (fun _ _ _ _ => L.le_antisymm _ _)
    (sortTree_sorted _ input) g ((sortTree_perm _ input).trans (group_perm _ _ _ _ _ hn hall).symm)

private theorem cost {p C : ℝ} (hp : 1 ≤ p) {t m : ℕ}
    (hm : (m : ℝ) ≤ C * (2 : ℝ) ^ (t + 1) * ((t + 1 : ℕ) : ℝ) ^ p) :
    (↑(4 * m + 10000 * 2 ^ (t + 1) * ((t + 1) + 10000 * (t + 1) + 1) : ℕ) : ℝ) ≤
      (8 * C + 200040000) * (2 : ℝ) ^ t * (1 + (t : ℝ)) ^ p := by
  push_cast at hm ⊢
  rw [pow_succ, add_comm (t : ℝ) 1] at hm ⊢
  have h : 1 + (t : ℝ) ≤ (1 + (t : ℝ)) ^ p := by
    simpa using Real.rpow_le_rpow_of_exponent_le (show 1 ≤ 1 + (t : ℝ) by simp) hp
  have e : (1 + (t : ℝ)) + 10000 * (1 + t) + 1 ≤ 10002 * (1 + (t : ℝ)) ^ p := by linarith
  have hmul := mul_le_mul_of_nonneg_left e (by positivity : (0 : ℝ) ≤ 2 ^ t)
  linarith

theorem sorting_of_tag {F : Type} [Field F] {p : ℝ} (hp : 1 ≤ p) (h : ShortTag F p) :
    Sorting F p := by
  obtain ⟨C, hC⟩ := h
  refine ⟨8 * C + 200040000, fun a => ?_⟩
  let t := wd a
  let _ := keyOrder a
  let _ := rowOrder a
  obtain ⟨z, hn, hall, he⟩ := sort_dict a (row_query a) (row_key a)
  obtain ⟨m, htag, hm⟩ := hC (t + 1) (by omega)
  have hw : wd (row a) ≤ 4 * (t + 1) := by simp [wd, t]; omega
  have hs := Tagged.sort_one htag hw (row_compare F a)
  exact ⟨z, _, _, hn, hall, hs, cost hp hm, he⟩

end Unification.OmegaNetworks.Lookup
end

section
/-! # Uniqueness of the guessed multiplicities and their product -/

namespace Unification.OmegaNetworks.Lookup

variable {F : Type} [Field F]

def expected (a : Wire) (xs : List (Val a)) :
    (l : ℕ) → Val (tree l a) → Val (tree l (count a))
  | 0, z => bits _ (xs.count z)
  | l + 1, z => (expected a xs l z.1, expected a xs l z.2)

def weight (a : Wire) (f : Val a → F) :
    (l : ℕ) → Val (tree l a) → Val (tree l (count a)) → F
  | 0, z, c => f z ^ value _ c
  | l + 1, z, c => weight a f l z.1 c.1 * weight a f l z.2 c.2

private theorem fold_queries (a : Wire) (z : Val a) (ok : Bool) (k : ℕ) :
    (List.replicate k (query a z)).foldl (step a) (ok, zero _) = (ok, bits _ k) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [List.replicate_succ', List.foldl_append, ih]
    simp [step, query, bits, Function.iterate_succ_apply']

theorem fold_dict (a : Wire) (xs : List (Val a)) (l : ℕ)
    (z : Val (tree l a)) (c : Val (tree l (count a))) (ok : Bool) :
    ((flatten l (dict a l z c)).flatMap (group a xs)).foldl (step a) (ok, zero _) =
      (ok && decide (expected a xs l z = c), zero _) := by
  induction l generalizing ok with
  | zero =>
    simp only [flatten, dict, List.flatMap_singleton, group, List.foldl_append]
    rw [fold_queries a z ok]
    rfl
  | succ l ih =>
    simp only [flatten, dict, List.flatMap_append, List.foldl_append, ih, expected]
    simp [Prod.ext_iff, Bool.and_assoc]

private theorem product_counts (a : Wire) (xs zs : List (Val a)) (f : Val a → F)
    (hn : zs.Nodup) (hall : ∀ z, z ∈ zs) :
    (zs.map fun z => f z ^ xs.count z).prod = (xs.map f).prod := by
  rw [← List.prod_toFinset _ hn, Finset.prod_list_map_count xs f]
  symm
  apply Finset.prod_subset
  · exact fun i _ => List.mem_toFinset.mpr (hall i)
  · intro i _ hi
    rw [List.count_eq_zero_of_not_mem (mt List.mem_toFinset.mpr hi), pow_zero]

private theorem weight_expected (a : Wire) (f : Val a → F) (xs : List (Val a))
    (hxs : xs.length < 2 ^ (wd a + 1)) (l : ℕ) (z : Val (tree l a)) :
    weight a f l z (expected a xs l z) = ((flatten l z).map fun x => f x ^ xs.count x).prod := by
  induction l with
  | zero =>
    simp only [weight, expected, flatten, List.map_singleton, List.prod_singleton]
    rw [value_bits (List.count_le_length.trans_lt hxs)]
  | succ l ih =>
    simp only [weight, expected, flatten, List.map_append, List.prod_append, ih]

theorem weight_lookup (a : Wire) (f : Val a → F) (x z : Val (tree (wd a) a))
    (hn : (flatten (wd a) z).Nodup) (hall : ∀ y : Val a, y ∈ flatten (wd a) z) :
    weight a f (wd a) z (expected a (flatten (wd a) x) (wd a) z) =
      ((flatten (wd a) x).map f).prod := by
  have len (l : ℕ) (x : Val (tree l a)) : (flatten l x).length = 2 ^ l := by
    induction l with
    | zero => rfl
    | succ l ih => simp [flatten, ih, pow_succ, mul_two]
  have hxs : (flatten (wd a) x).length < 2 ^ (wd a + 1) := by
    rw [len, pow_succ]
    have := pow_pos (by decide : 0 < 2) (wd a)
    omega
  rw [weight_expected a f _ hxs, product_counts _ _ _ _ hn hall]

end Unification.OmegaNetworks.Lookup
end

section
/-!
# Simultaneous evaluation at all query positions

One sorting call handles query rows and a fixed dictionary carrying
guessed counts. The trace contracts the count wires with binary weights.
Exactly one assignment passes the scan, including in positive characteristic.
-/

namespace Unification.OmegaNetworks.Lookup

variable (K : Type) [Field K] (a : Wire)

theorem queries_net (l : ℕ) :
    DNet K (tree l a) (tree l (row a)) (queries a l) (2 ^ l * wd (row a)) := by
  induction l with
  | zero =>
    rw [pow_zero, one_mul]
    exact ((DNet.id K a).par (const_net K (state a) (false, zero _))).pre (.unit' _)
  | succ l ih =>
    rw [pow_succ, mul_two, add_mul]
    exact ih.par ih

theorem dict_net (l : ℕ) (z : Val (tree l a)) :
    DNet K (tree l (count a)) (tree l (row a)) (dict a l z) (2 ^ l * wd (row a)) := by
  induction l with
  | zero =>
    rw [pow_zero, one_mul]
    have payload := ((const_net K .bit true).par (DNet.id K (count a))).pre
      ((Rewire.unit' _).comp (.swap _ _))
    exact ((const_net K a z).par payload).pre ((Rewire.unit' _).comp (.swap _ _))
  | succ l ih =>
    rw [pow_succ, mul_two, add_mul]
    exact (ih z.1).par (ih z.2)

theorem weights_net (f : Val a → K) (l : ℕ) (z : Val (tree l a)) :
    Net K .unit (tree l (count a)) (fun _ y => weight a f l z y) (2 ^ l * (wd a + 1)) := by
  induction l with
  | zero =>
    rw [pow_zero, one_mul]
    exact weight_net K _ (f z)
  | succ l ih =>
    rw [pow_succ, mul_two, add_mul]
    exact ((ih z.1).par (ih z.2)).pre (.unit' .unit)

private theorem batch (f : Val a → K) (z : Val (tree (wd a) a))
    (hn : (flatten (wd a) z).Nodup) (hall : ∀ y : Val a, y ∈ flatten (wd a) z)
    {sort : Val (tree (wd a + 1) (row a)) → Val (tree (wd a + 1) (row a))} {m : ℕ}
    (hs : DNet K (tree (wd a + 1) (row a)) (tree (wd a + 1) (row a)) sort m)
    (he : ∀ x c, flatten (wd a + 1) (sort (queries a (wd a) x, dict a (wd a) z c)) =
      (flatten (wd a) (dict a (wd a) z c)).flatMap (group a (flatten (wd a) x))) :
    ∃ v ≤ m + 2006 * 2 ^ (wd a) * (1 + wd a),
      Net K (tree (wd a) a) .unit (fun x _ => ((flatten (wd a) x).map f).prod) v := by
  let t := wd a
  have prep := (queries_net K a t).par (dict_net K a t z)
  obtain ⟨v, hv, accept⟩ := (prep.comp hs).comp (scan_net K a (t + 1))
  have pin := Net.table (F := K) .bit .unit (fun b _ => if b then 1 else 0) (by decide)
  have test := accept.comp pin
  have valid : Net K (.pair (tree t a) (tree t (count a))) .unit
      (fun y _ => if expected a (flatten t y.1) t z = y.2 then 1 else 0) (v + 1) := by
    convert test using 1
    funext y u
    simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    have eqn : scan a (t + 1) (sort (queries a t y.1, dict a t z y.2)) =
        decide (expected a (flatten t y.1) t z = y.2) := by
      unfold scan
      rw [he, fold_dict a (flatten t y.1) t z y.2 true, Bool.true_and]
    simp only [eqn, decide_eq_true_eq]
  have out := ((valid.par (weights_net K a f t z)).pre (.unit' _)).trace
  refine ⟨v + 1 + 2 ^ t * (wd a + 1), ?_, ?_⟩
  · have h2 : 0 < 2 ^ t := pow_pos (by decide) _
    simp only [wd, wd_word, pow_succ] at hv
    change v + 1 + 2 ^ t * (wd a + 1) ≤ m + 2006 * 2 ^ t * (1 + wd a)
    nlinarith only [h2, hv]
  · simpa only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true,
      t, weight_lookup a f _ z hn hall] using out

/-- The constant is uniform over extensions, table arities and entries. -/
theorem lookup_net {F : Type} [Field F] {p : ℝ} (hp : 1 ≤ p) (hs : Sorting F p) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (K : Type) (_ : Field K) (_ : Algebra F K) (a : Wire) (f : Val a → K),
      ∃ v : ℕ, Net K (tree (wd a) a) .unit (fun x _ => ((flatten (wd a) x).map f).prod) v ∧
        (v : ℝ) ≤ C * (2 : ℝ) ^ wd a * (1 + (wd a : ℝ)) ^ p := by
  obtain ⟨C, hC⟩ := hs
  refine ⟨max C 0 + 2006, by linarith [le_max_right C 0], ?_⟩
  intro K _ _ a f
  obtain ⟨z, sort, m, hn, hall, ⟨w, hw, hsort⟩, hm, he⟩ := hC a
  have hsort' : DNet K (tree (wd a + 1) (row a)) (tree (wd a + 1) (row a)) sort m := by
    refine ⟨w, hw, ?_⟩
    simpa only [apply_ite (algebraMap F K), map_one, map_zero] using hsort.map (algebraMap F K)
  obtain ⟨v, hv, hnet⟩ := batch K a f z hn hall hsort' he
  refine ⟨v, hnet, ?_⟩
  have h : (1 + (wd a : ℝ)) ≤ (1 + (wd a : ℝ)) ^ p := by
    simpa using Real.rpow_le_rpow_of_exponent_le (show 1 ≤ 1 + (wd a : ℝ) by simp) hp
  calc
    (v : ℝ) ≤ m + 2006 * (2 : ℝ) ^ wd a * (1 + (wd a : ℝ)) := by exact_mod_cast hv
    _ ≤ C * (2 : ℝ) ^ wd a * (1 + (wd a : ℝ)) ^ p +
        2006 * (2 : ℝ) ^ wd a * (1 + (wd a : ℝ)) ^ p :=
      add_le_add hm (mul_le_mul_of_nonneg_left h (by positivity))
    _ = (C + 2006) * (2 : ℝ) ^ wd a * (1 + (wd a : ℝ)) ^ p := by ring
    _ ≤ _ := by gcongr; exact le_max_left _ _

end Unification.OmegaNetworks.Lookup
end

/-!
# Substituting batched lookups into a wide network

A vertex of arity `t` uses batches of `2^t` copies. Repeating these to reach
a common batch size `2^u` costs at most a constant times `(1 + u)^(p - 1)`
per incident bit per copy, with one extra unit per vertex.
-/

namespace Unification.OmegaNetworks.Lookup

variable {K : Type} [Field K] {a b : Wire}

private def paired (k : Val a → Val b → K) (x : Val (.pair a b)) (_ : Val .unit) : K :=
  k x.1 x.2

private theorem power_paired (k : Val a → Val b → K) (d : ℕ)
    (x : Val (.pair (copies a d) (copies b d))) :
    power (paired k) d (zipCopies a b d x) (unitCopies d) = power k d x.1 x.2 := by
  induction d with
  | zero => rfl
  | succ d ih => simp only [power, paired, zipCopies, unitCopies, ih]

private theorem split_batch {k : Val a → Val b → K} {t v : ℕ}
    (h : Net K (tree t (.pair a b)) .unit
      (fun x _ => ((flatten t x).map (fun z => k z.1 z.2)).prod) v) :
    Net K (copies a (2 ^ t)) (copies b (2 ^ t)) (power k (2 ^ t)) (v + 2 ^ t * wd b) := by
  let d := 2 ^ t
  have g : Net K (copies (.pair a b) d) (copies .unit d) (power (paired k) d) v :=
    h.rewire (.treeCopies (.pair a b) t) (.unitCopies d)
      (fun x _ => power_tree (paired k) t x (unitCopies d))
  have j := (g.pre (.zipCopies a b d)).post (.unitCopies d)
  simp only [power_paired] at j
  simpa only [wd_copies] using j.curry

private theorem vertex_cost {C p : ℝ} (hC : 1 ≤ C) (hp : 1 ≤ p) {t u v b : ℕ}
    (ht : t ≤ u) (hb : b ≤ t) (hv : (v : ℝ) ≤ C * (2 : ℝ) ^ t * (1 + (t : ℝ)) ^ p) :
    ((2 ^ (u - t) * (v + 2 ^ t * b) : ℕ) : ℝ) ≤
      (C + 1) * (2 : ℝ) ^ u * (1 + (u : ℝ)) ^ (p - 1) * (1 + (t : ℝ)) := by
  have hbase : 1 ≤ 1 + (t : ℝ) := by simp
  have hb' : (b : ℝ) ≤ (1 + (t : ℝ)) ^ p := calc
    (b : ℝ) ≤ (t : ℝ) := by exact_mod_cast hb
    _ ≤ 1 + (t : ℝ) := by linarith
    _ ≤ _ := by simpa using Real.rpow_le_rpow_of_exponent_le hbase hp
  have hpow : (2 : ℝ) ^ (u - t) * 2 ^ t = 2 ^ u := by rw [← pow_add, Nat.sub_add_cancel ht]
  have hsplit : (1 + (t : ℝ)) ^ p = (1 + (t : ℝ)) ^ (p - 1) * (1 + (t : ℝ)) := by
    rw [Real.rpow_sub (by positivity), Real.rpow_one, div_mul_cancel₀ _ (by positivity)]
  push_cast
  calc
    _ ≤ 2 ^ (u - t) * (C * 2 ^ t * (1 + (t : ℝ)) ^ p + 2 ^ t * (1 + (t : ℝ)) ^ p) := by gcongr
    _ = (C + 1) * (2 : ℝ) ^ u * (1 + (t : ℝ)) ^ (p - 1) * (1 + (t : ℝ)) := by rw [← hpow, hsplit]; ring
    _ ≤ _ := by gcongr

/-- A uniform sorting bound suffices for arbitrary labels and all extensions. -/
theorem lookup_network {F : Type} [Field F] {p : ℝ} (hp : 1 ≤ p) (hs : Sorting F p) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (K : Type) (_ : Field K) (_ : Algebra F K)
      (u : ℕ) (L : Set (Table K)) (a b : Wire) (k : Val a → Val b → K) (s : ℕ),
      Wide K u L a b k s →
      ∃ v : ℕ, Net K (copies a (2 ^ u)) (copies b (2 ^ u)) (power k (2 ^ u)) v ∧
        (v : ℝ) ≤ C * (2 : ℝ) ^ u * s * (1 + (u : ℝ)) ^ (p - 1) := by
  obtain ⟨C, hC, batch⟩ := lookup_net hp hs
  refine ⟨C + 1, by linarith, ?_⟩
  intro K fk ak u L a b k s h
  rw [mul_right_comm ((C + 1) * (2 : ℝ) ^ u)]
  apply h.substitute
  intro A B f hab
  let t := wd A + wd B
  obtain ⟨v, hv, hb⟩ := batch K fk ak (.pair A B) (fun z => f z.1 z.2)
  let d := 2 ^ (u - t)
  refine ⟨d * (v + 2 ^ t * wd B), ?_, vertex_cost hC hp hab (Nat.le_add_left _ _) hb⟩
  have hpow : 2 ^ t * d = 2 ^ u := by dsimp [d, t]; rw [← pow_add, Nat.add_sub_of_le hab]
  rw [← hpow]
  exact ((split_batch (k := f) hv).power d).rewire
    (.joinCopies A (2 ^ t) d) (.joinCopies B (2 ^ t) d) (power_join f (2 ^ t) d)

end Unification.OmegaNetworks.Lookup
