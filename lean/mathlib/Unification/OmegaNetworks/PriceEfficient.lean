-- SPDX-License-Identifier: Apache-2.0
-- Adapted to the local tensor and price definitions.
import Unification.OmegaNetworks.PriceSorting
import Mathlib.GroupTheory.Perm.ViaEmbedding
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Order.Preorder.Finite

/-!
# Near-linear controllers on packed addresses

An input permutation and each output permutation are extended by
the identity outside the label set. Circuits may depend on the
height and the fixed address format. Their cost exponent is uniform.
-/

noncomputable section
namespace Unification.OmegaNetworks.Compression.Coloring

open scoped Classical
open Equiv

variable {F J : Type} [Field F] {X : J → Type} {h : J → ℕ} {e : ∀ j, X j ↪ B (h j)}

abbrev Family (X : J → Type) := ∀ j, Equiv.Perm (X j) → Equiv.Perm (X j)

abbrev pack {T : Type} {h : ℕ} (i : T ↪ B h) (g : Equiv.Perm T) : (Perm h).obj :=
  ⇑(Equiv.Perm.viaEmbeddingHom i g)

def Efficient (F : Type) [Field F] (e : ∀ j, X j ↪ B (h j)) (g : Family X) : Prop :=
  ∃ c : ℕ, ∀ j, ∃ f, Cheap F (h j) (h j) (Perm (h j)) (Perm (h j)) f c ∧
    ∀ p, f (pack (e j) p) = pack (e j) (g j p)

private theorem perm_width (h : ℕ) : (Perm h).width ≤ 2 ^ h * (100 + h) ^ 1 := by
  simp [Perm]

theorem efficient_fixed (F : Type) [Field F] (e : ∀ j, X j ↪ B (h j))
    (g : ∀ j, Equiv.Perm (X j)) : Efficient F e (fun j _ => g j) :=
  ⟨2, fun j => ⟨_, Cheap.const F (perm_width _) (perm_width _) (pack (e j) (g j)), fun _ => rfl⟩⟩

theorem efficient_target (F : Type) [Field F] (e : ∀ j, X j ↪ B (h j)) :
    Efficient F e (fun _ p => p) :=
  ⟨2, fun _ => ⟨_, Cheap.id F (perm_width _), fun _ => rfl⟩⟩

variable {g g' : Family X}

theorem Efficient.mul (hg : Efficient F e g) (hg' : Efficient F e g') : Efficient F e (g * g') := by
  obtain ⟨c, hc⟩ := hg
  obtain ⟨d, hd⟩ := hg'
  refine ⟨max (max c d + 1) 8 + 1, fun j => ?_⟩
  obtain ⟨u, hu, he⟩ := hc j
  obtain ⟨v, hv, hf⟩ := hd j
  refine ⟨_, (hu.pair hv).comp (Cheap.lookup F (h j) (h j) (.addr (h j)) le_rfl (by simp)), ?_⟩
  intro p
  simp only [Function.comp_apply, he, hf, Pi.mul_apply, pack, map_mul]
  rfl

private def clean {T : Type} {n : ℕ} (i : T ↪ B n) (x : (Perm n).obj) (a : B n) :=
  if a ∈ Set.range i then x a else a

private theorem cheap_clean {T : Type} {n : ℕ} (i : T ↪ B n) :
    Cheap F n n (Perm n) (Perm n) (clean i) 2 := by
  have he (x : (Perm n).pins → Bool) (a : B n) (b : slots (word n)) :
      ((Perm n).code ∘ clean i ∘ (Perm n).code.symm) x (a, b) =
        if a ∈ Set.range i then x (a, b) else (Format.addr n).code a b := by
    change (Format.addr n).code (clean i ((Perm n).code.symm x) a) b = _
    unfold clean
    split
    · exact congrFun ((Perm n).code.apply_symm_apply x) (a, b)
    · rfl
  have hc : Install.Depends ((Perm n).code ∘ clean i ∘ (Perm n).code.symm) 1 := by
    rintro ⟨a, b⟩
    refine ⟨{(a, b)}, by simp, fun x y h => ?_⟩
    rw [he, he, h (a, b) (Finset.mem_singleton_self _)]
  refine ⟨_, hc.bnet F, ?_⟩
  change (Perm n).width + (Perm n).width + ((Perm n).width + 34 * (Perm n).width) ≤ _
  simp only [Perm, Format.width_vec, Format.width_addr]
  calc
    _ = 2 ^ n * (37 * n) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ (by nlinarith)

theorem efficient_of_on
    {c : ℕ} (hh : ∀ j, ∃ f, Cheap F (h j) (h j) (Perm (h j)) (Perm (h j)) f c ∧
      ∀ p a, f (pack (e j) p) (e j a) = e j (g j p a)) : Efficient F e g := by
  refine ⟨max c 2 + 1, fun j => ?_⟩
  obtain ⟨f, hf, he⟩ := hh j
  refine ⟨_, hf.comp (cheap_clean (e j)), fun p => ?_⟩
  funext a
  change clean (e j) _ a = (g j p).viaEmbedding (e j) a
  unfold clean
  split
  · rename_i ha
    obtain ⟨b, rfl⟩ := ha
    rw [Equiv.Perm.viaEmbedding_apply]
    exact he _ _
  · exact (Equiv.Perm.viaEmbedding_apply_of_notMem _ _ _ ‹_›).symm

variable [∀ j, Fintype (X j)] [∀ j, Nonempty (X j)]

/-- A single output circuit for all valid inputs induces three
permutation families, each with a uniform polynomial overhead. -/
theorem Efficient.factor {C A D : J → Type} [∀ j, Fintype (A j)] [∀ j, Fintype (D j)]
    (s : ∀ j, X j ≃ C j × (A j × D j)) {c : ℕ} (H : Factors F c) (hg : Efficient F e g)
    (hf : ∀ j p x, (s j (g j p x)).1 = (s j x).1) :
    ∃ u v w : Family X, Efficient F e u ∧ Efficient F e v ∧ Efficient F e w ∧ g = u * v * w ∧
      (∀ j p x, (s j (u j p x)).1 = (s j x).1 ∧ (s j (u j p x)).2.1 = (s j x).2.1) ∧
      (∀ j p x, (s j (v j p x)).1 = (s j x).1 ∧ (s j (v j p x)).2.2 = (s j x).2.2) ∧
      (∀ j p x, (s j (w j p x)).1 = (s j x).1 ∧ (s j (w j p x)).2.1 = (s j x).2.1) := by
  have (j : J) : Finite (C j) := Finite.of_surjective (fun x => (s j x).1) (by
    intro a
    exact ⟨(s j).symm (a, (s j (Classical.arbitrary _)).2), by simp⟩)
  let (j : J) : Fintype (C j) := Fintype.ofFinite _
  choose f hc he using fun j => H (h j) _ _ _ _ (s j) (e j)
  obtain ⟨d, hd⟩ := hg
  choose f' hc' he' using hd
  have hy (j) (p : Equiv.Perm (X j)) (x : X j) :
      f' j (pack (e j) p) (e j x) = e j (g j p x) := by
    rw [he']
    exact Equiv.Perm.viaEmbedding_apply _ _ _
  choose u v w heq hu hv hw hu' hv' hw' using
    fun j p => he j (g j p) (hf j p) _ (hy j p)
  have hb (j) := (hc' j).comp (hc j)
  refine ⟨u, v, w, ?_, ?_, ?_, funext (fun j => funext (heq j)), hu, hv, hw⟩
  · exact efficient_of_on (fun j => ⟨_, (hb j).fst, hu' j⟩)
  · exact efficient_of_on (fun j => ⟨_, (hb j).snd.fst, hv' j⟩)
  · exact efficient_of_on (fun j => ⟨_, (hb j).snd.snd, hw' j⟩)

end Unification.OmegaNetworks.Compression.Coloring

section
/-!
# Halving integral edge multiplicities

Split the edges of odd multiplicity at both sets of vertices. Keeping
the colour with fewer odd dummy edges halves every vertex degree and
at least halves the total number of dummy edges.
-/

namespace Unification.OmegaNetworks.Compression.Coloring

variable {h k : ℕ}

def stock (f : Fin (2 ^ h) → Fin (2 ^ k)) (m : Fin (2 ^ h) → ℕ) (j : Fin (2 ^ k)) :=
  ∑ i ∈ Finset.univ.filter (fun i => f i = j), m i

def dummyStock (δ : Fin (2 ^ h) → Bool) (m : Fin (2 ^ h) → ℕ) :=
  ∑ i ∈ Finset.univ.filter (fun i => δ i), m i

def oddMask (m : Fin (2 ^ h) → ℕ) (i : Fin (2 ^ h)) := decide (m i % 2 = 1)

def minority (δ a c : Fin (2 ^ h) → Bool) : Bool :=
  decide ((Finset.univ.filter (fun i => δ i = true ∧ a i = true ∧ c i = true)).card ≤
    (Finset.univ.filter (fun i => δ i = true ∧ a i = true ∧ c i = false)).card)

def halve (f g : Fin (2 ^ h) → Fin (2 ^ k)) (δ : Fin (2 ^ h) → Bool) (m : Fin (2 ^ h) → ℕ)
    (i : Fin (2 ^ h)) : ℕ :=
  let a := oddMask m
  let c := split f g a
  m i / 2 + if a i && (c i == minority δ a c) then 1 else 0

variable {f g : Fin (2 ^ h) → Fin (2 ^ k)} {δ : Fin (2 ^ h) → Bool} {m : Fin (2 ^ h) → ℕ}

private theorem stock_sum (S : Finset (Fin (2 ^ h))) (m : Fin (2 ^ h) → ℕ) :
    ∑ i ∈ S, m i = 2 * (∑ i ∈ S, m i / 2) + (S.filter (fun i => oddMask m i)).card := by
  rw [Finset.mul_sum, Finset.card_filter, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [oddMask, decide_eq_true_eq]
  split <;> omega

private theorem halve_sum (S : Finset (Fin (2 ^ h))) :
    ∑ i ∈ S, halve f g δ m i = (∑ i ∈ S, m i / 2) +
      (S.filter (fun i => oddMask m i = true ∧
        split f g (oddMask m) i = minority δ (oddMask m) (split f g (oddMask m)))).card := by
  simp only [halve, Bool.and_eq_true, beq_iff_eq, Finset.sum_add_distrib, Finset.card_filter]

private theorem even_mask (hf : ∀ j, Even (stock f m j)) : EvenFibers f (oddMask m) := by
  intro j
  obtain ⟨n, hn⟩ := hf j
  rw [stock, stock_sum] at hn
  simp only [Finset.filter_filter, and_comm (a := f _ = j)] at hn
  refine ⟨n - ∑ i ∈ Finset.univ.filter (fun i => f i = j), m i / 2, ?_⟩
  omega

theorem stock_halve (hf : ∀ j, Even (stock f m j)) (hg : ∀ j, Even (stock g m j))
    (δ : Fin (2 ^ h) → Bool) (j : Fin (2 ^ k)) :
    2 * stock f (halve f g δ m) j = stock f m j ∧
    2 * stock g (halve f g δ m) j = stock g m j := by
  let a := oddMask m
  let c := split f g a
  let b := minority δ a c
  have aux (p : Fin (2 ^ h) → Fin (2 ^ k))
      (hp : 2 * (Finset.univ.filter (fun i => a i = true ∧ p i = j ∧ c i = b)).card =
        (Finset.univ.filter (fun i => a i = true ∧ p i = j)).card) :
      2 * stock p (halve f g δ m) j = stock p m j := by
    unfold stock
    rw [halve_sum, stock_sum _ m, mul_add]
    simp only [Finset.filter_filter, and_comm (a := p _ = j) (b := oddMask m _ = true),
      and_left_comm (a := p _ = j)]
    exact congrArg _ hp
  obtain ⟨hl, hr⟩ := split_balanced (even_mask hf) (even_mask hg) j b
  exact ⟨aux f hl, aux g hr⟩

private theorem minority_le (δ a c : Fin (2 ^ h) → Bool) :
    2 * (Finset.univ.filter fun i => δ i = true ∧ a i = true ∧ c i = minority δ a c).card ≤
      (Finset.univ.filter fun i => δ i = true ∧ a i = true).card := by
  let S := Finset.univ.filter (fun i => δ i = true ∧ a i = true)
  let num (b : Bool) := (Finset.univ.filter fun i => δ i = true ∧ a i = true ∧ c i = b).card
  have hs : num true + num false = S.card := by
    have he := Finset.card_filter_add_card_filter_not (s := S) (fun i => c i = true)
    simpa [S, num, Finset.filter_filter, and_assoc] using he
  change 2 * num (decide (num true ≤ num false)) ≤ S.card
  by_cases hd : num true ≤ num false
  · rw [decide_eq_true hd]
    omega
  · rw [decide_eq_false hd]
    omega

theorem dummy_halve (f g : Fin (2 ^ h) → Fin (2 ^ k)) (δ : Fin (2 ^ h) → Bool) (m : Fin (2 ^ h) → ℕ) :
    2 * dummyStock δ (halve f g δ m) ≤ dummyStock δ m := by
  unfold dummyStock
  rw [halve_sum, stock_sum _ m, mul_add]
  simp only [Finset.filter_filter]
  exact Nat.add_le_add_left (minority_le δ _ _) _

theorem halve_le (f g : Fin (2 ^ h) → Fin (2 ^ k)) (δ : Fin (2 ^ h) → Bool)
    (m : Fin (2 ^ h) → ℕ) (i : Fin (2 ^ h)) : halve f g δ m i ≤ m i := by
  simp only [halve, Bool.and_eq_true, oddMask, decide_eq_true_eq]
  split <;> omega

/-- Starting at power-of-two degree, repeated halving selects one edge
at each supported vertex. A strictly smaller dummy budget vanishes. -/
theorem perfect {d : ℕ} (S : Finset (Fin (2 ^ k)))
    (hf : ∀ j, stock f m j = if j ∈ S then 2 ^ d else 0)
    (hg : ∀ j, stock g m j = if j ∈ S then 2 ^ d else 0) (hd : dummyStock δ m < 2 ^ d) :
    let y := (halve f g δ)^[d] m
    (∀ j, stock f y j = if j ∈ S then 1 else 0) ∧
    (∀ j, stock g y j = if j ∈ S then 1 else 0) ∧
    (∀ i, y i ≤ m i) ∧ ∀ i, δ i = true → y i = 0 := by
  induction d generalizing m with
  | zero =>
    refine ⟨hf, hg, fun i => le_rfl, fun i hi => ?_⟩
    change m i = 0
    have h : m i ≤ dummyStock δ m := Finset.single_le_sum (fun _ _ => Nat.zero_le _) (by simp [hi])
    omega
  | succ d ih =>
    have he (j : Fin (2 ^ k)) : Even (if j ∈ S then 2 ^ (d + 1) else 0 : ℕ) := by
      split
      · exact ⟨2 ^ d, by rw [pow_succ, mul_two]⟩
      · exact ⟨0, rfl⟩
    have hp := stock_halve (fun j => (hf j).symm ▸ he j) (fun j => (hg j).symm ▸ he j) δ
    have next (j : Fin (2 ^ k)) :
        stock f (halve f g δ m) j = (if j ∈ S then 2 ^ d else 0) ∧
        stock g (halve f g δ m) j = (if j ∈ S then 2 ^ d else 0) := by
      obtain ⟨hl, hr⟩ := hp j
      rw [hf, pow_succ] at hl
      rw [hg, pow_succ] at hr
      split_ifs at * <;> omega
    have hs := dummy_halve f g δ m
    rw [pow_succ] at hd
    obtain ⟨hl, hr, hm, hz⟩ := ih (fun j => (next j).1) (fun j => (next j).2) (by omega)
    rw [Function.iterate_succ_apply]
    exact ⟨hl, hr, fun i => (hm i).trans (halve_le f g δ m i), hz⟩

end Unification.OmegaNetworks.Compression.Coloring
end

section
/-! # Incrementing and shifting little-endian addresses -/

namespace Unification.OmegaNetworks.Compression.Coloring

def double {n : ℕ} (x : B n) (b : Bool) : B (n + 1) :=
  ⟨2 * x.val + b.toNat, by have := x.isLt; cases b <;> simp [pow_succ] <;> omega⟩

def half {n : ℕ} (x : B n) : B n := ⟨x.val / 2, (Nat.div_le_self ..).trans_lt x.isLt⟩

def odd {n : ℕ} (x : B n) : Bool := decide (x.val % 2 = 1)

private theorem inc_value (n : ℕ) (x : Val (word n)) :
    Lookup.value n (Lookup.inc n x) =
      if Lookup.value n x + 1 < 2 ^ n then Lookup.value n x + 1 else 0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    obtain ⟨b, y⟩ := x
    have := Control.value_lt n y
    cases b <;> simp [Lookup.inc, Lookup.value, ih, pow_succ] <;> split_ifs <;> omega

private def extend : (n : ℕ) → Val (word n) → Val (word (n + 1))
  | 0, _ => (false, ())
  | n + 1, x => (x.1, extend n x.2)

private theorem extend_value (n : ℕ) (x : Val (word n)) :
    Lookup.value (n + 1) (extend n x) = Lookup.value n x := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change x.1.toNat + 2 * Lookup.value (n + 1) (extend n x.2) = _
    rw [ih]
    rfl

variable (F : Type) [Field F]

private theorem extend_net (n : ℕ) : DNet F (word n) (word (n + 1)) (extend n) (n + 1) := by
  induction n with
  | zero => exact DNet.table F _ _ _ (by decide)
  | succ n ih => exact ((DNet.id F .bit).par ih).mono (by simp [wd]; omega)

/-- Append a zero as the new most significant bit. -/
theorem numeric_extend (n : ℕ) :
    Circuit F (.addr n) (.addr (n + 1))
      (fun x => Fin.castLE (by rw [pow_succ]; omega) x) (n + 1) := by
  apply Circuit.of_dnet (.refl _) (.refl _) (extend_net F n)
  intro x
  simp only [Equiv.coe_refl, Function.comp_id]
  rw [decode_addr, ← code_addr]
  congr 1
  exact Fin.ext (extend_value n x)

theorem numeric_select (n : ℕ) :
    Circuit F (.pair (.pair (.addr n) (.addr n)) .bit) (.addr n)
      (fun x => if x.2 then x.1.1 else x.1.2) (1000 * (1 + n)) := by
  apply Circuit.of_dnet (.refl _) (.refl _) ((selectWord F n).mono (n := 1000 * (1 + n)) (by omega))
  intro x
  let f (p : (B n × B n) × Bool) := (Format.addr n).code (if p.2 then p.1.1 else p.1.2)
  have hd : (Format.pair (.pair (.addr n) (.addr n)) .bit).code.symm
      (bits (.pair (.pair (word n) (word n)) .bit) x) =
      ((Control.index n x.1.1, Control.index n x.1.2), x.2) :=
    Prod.ext (decode_pair n x.1) rfl
  refine Eq.trans ?_ (congrArg f hd.symm)
  obtain ⟨⟨a, b⟩, c⟩ := x
  cases c <;> exact (code_addr n _).symm

theorem numeric_inc (n : ℕ) :
    Circuit F (.addr n) (.addr n) (fun x => x + 1) (1000 * (1 + n)) := by
  apply Circuit.of_dnet (.refl _) (.refl _) ((Lookup.inc_net F n).mono (n := 1000 * (1 + n)) (by omega))
  intro x
  simp only [Equiv.coe_refl, Function.comp_id]
  rw [decode_addr n x, ← code_addr n (Lookup.inc n x)]
  congr 1
  apply Fin.ext
  change Lookup.value n (Lookup.inc n x) = (Lookup.value n x + 1 % 2 ^ n) % 2 ^ n
  rw [Nat.add_mod_mod, inc_value]
  have := Control.value_lt n x
  split_ifs with h
  · exact (Nat.mod_eq_of_lt h).symm
  · rw [show Lookup.value n x + 1 = 2 ^ n by omega, Nat.mod_self]

theorem numeric_double (n : ℕ) :
    Circuit F (.pair (.addr n) .bit) (.addr (n + 1)) (fun x => double x.1 x.2) (1000 * (1 + n)) := by
  have h := (DNet.id F (.pair (word n) .bit)).post (.swap _ _)
  apply Circuit.of_dnet (.refl _) (.refl _) (h.mono (n := 1000 * (1 + n)) (by simp [wd]; omega))
  intro x
  change bits (word (n + 1)) (x.2, x.1) =
    (Format.addr (n + 1)).code (double ((Format.addr n).code.symm (bits (word n) x.1)) x.2)
  rw [decode_addr, ← code_addr]
  congr 1
  apply Fin.ext
  exact Nat.add_comm _ _

theorem numeric_half (n : ℕ) :
    Circuit F (.addr n) (.addr n) half (1000 * (1 + n)) := by
  cases n with
  | zero =>
    convert (Circuit.id F (.addr 0)).mono (n := 1000 * (1 + 0)) (by simp) using 1
    funext x
    exact @Subsingleton.elim (Fin 1) _ _ _
  | succ n =>
    have h := (DNet.snd F .bit (word n)).comp (extend_net F n)
    apply Circuit.of_dnet (.refl _) (.refl _) (h.mono (n := 1000 * (1 + (n + 1))) (by simp [wd]; omega))
    intro x
    change bits (word (n + 1)) (extend n x.2) =
      (Format.addr (n + 1)).code (half ((Format.addr (n + 1)).code.symm (bits (word (n + 1)) x)))
    rw [decode_addr, ← code_addr]
    congr 1
    apply Fin.ext
    change Lookup.value (n + 1) (extend n x.2) = Lookup.value (n + 1) x / 2
    obtain ⟨b, x⟩ := x
    rw [extend_value]
    cases b <;> simp [Lookup.value]
    omega

theorem numeric_odd (n : ℕ) :
    Circuit F (.addr n) .bit odd (1000 * (1 + n)) := by
  cases n with
  | zero =>
    have h := Lookup.const_net F .bit false
    apply Circuit.of_dnet (.refl _) (.refl _) (h.mono (n := 1000 * (1 + 0)) (by decide))
    intro x
    rfl
  | succ n =>
    have h := DNet.fst F .bit (word n)
    apply Circuit.of_dnet (.refl _) (.refl _) (h.mono (n := 1000 * (1 + (n + 1))) (by simp [wd]; omega))
    intro x
    change bits .bit x.1 = bits .bit (odd ((Format.addr (n + 1)).code.symm (bits (word (n + 1)) x)))
    rw [decode_addr]
    congr 1
    change x.1 = decide (Lookup.value (n + 1) x % 2 = 1)
    obtain ⟨b, x⟩ := x
    cases b <;> simp [Lookup.value]

end Unification.OmegaNetworks.Compression.Coloring
end

section
/-! # Inverting an explicitly listed permutation by sorting -/

namespace Unification.OmegaNetworks.Compression.Coloring

private theorem sorted_inverse {h : ℕ} (g : Equiv.Perm (B h)) :
    permutation g (fun _ => true) = g.symm := by
  let σ := permutation g (fun _ => true)
  have hm : Monotone (g ∘ σ) := by
    intro i j hij
    have he := Tuple.monotone_sort (fun a => toLex (false, toLex (g a, a))) hij
    change toLex (false, toLex (g (σ i), σ i)) ≤ toLex (false, toLex (g (σ j), σ j)) at he
    rcases Prod.Lex.toLex_le_toLex.mp he with he | ⟨_, he⟩
    · exact (lt_irrefl _ he).elim
    rcases Prod.Lex.toLex_le_toLex.mp he with hl | ⟨he, _⟩
    · exact hl.le
    · exact he.le
  have he := (hm.strictMono_of_injective (g.injective.comp σ.injective)).eq_id
  exact Equiv.ext (fun i => g.eq_symm_apply.mpr (congrFun he i))

theorem cheap_inverse (F : Type) [Field F] (h : ℕ) :
    ∃ f, Cheap F h h (Perm h) (Perm h) f 100 ∧
      ∀ g : Equiv.Perm (B h), f g = ⇑g.symm := by
  have hp : (Perm h).width ≤ 2 ^ h * (100 + h) ^ 1 := by simp [Perm]
  have hb : (Format.vec h .bit).width ≤ 2 ^ h * (100 + h) ^ 1 := by
    rw [Format.width_vec, Format.width_bit, pow_one]
    exact Nat.mul_le_mul_left _ (by omega)
  have he : Cheap F h h (.pair (Perm h) (.vec h .bit)) (Perm h)
      (fun x => ⇑(permutation x.1 x.2)) 80 := by
    obtain ⟨m, hm, hc⟩ := cheap_permutation F h h
    refine ⟨m, hm, hc.trans (Nat.mul_le_mul_left _ ?_)⟩
    rw [show 80 = 2 * 40 from rfl, pow_mul]
    exact Nat.pow_le_pow_left (by nlinarith) _
  have hi := (Cheap.id F hp).pair (Cheap.const F hp hb (fun _ => true))
  refine ⟨_, (hi.comp he).mono (by decide), fun g => ?_⟩
  change ⇑(permutation g (fun _ => true)) = ⇑g.symm
  rw [sorted_inverse]

end Unification.OmegaNetworks.Compression.Coloring
end

/-!
# The permutation group for finite detection

A world chooses one input permutation at each height. Evaluation at
these inputs is a group homomorphism. The choice of a controller
depends on the height but is independent of the input.
-/

noncomputable section
namespace Unification.OmegaNetworks.Compression.Coloring

open scoped Classical
variable {F J : Type} [Field F] {X : J → Type} {h : J → ℕ} {e : ∀ j, X j ↪ B (h j)}

theorem Efficient.inv {g : Family X} (hg : Efficient F e g) : Efficient F e g⁻¹ := by
  obtain ⟨c, hc⟩ := hg
  refine ⟨max c 100 + 1, fun j => ?_⟩
  obtain ⟨f, hf, he⟩ := hc j
  obtain ⟨v, hv, hi⟩ := cheap_inverse F (h j)
  refine ⟨_, hf.comp hv, fun p => ?_⟩
  simp only [Function.comp_apply, he, pack, Pi.inv_apply, map_inv]
  exact hi _

variable (F e)

def controllers : Subgroup (Family X) where
  carrier := {g | Efficient F e g}
  one_mem' := efficient_fixed F e 1
  mul_mem' := Efficient.mul
  inv_mem' := Efficient.inv

def target : controllers F e := ⟨fun _ p => p, efficient_target F e⟩

def read (t : ∀ j, Equiv.Perm (X j)) : controllers F e →* (∀ j, Equiv.Perm (X j)) where
  toFun g j := g.val j (t j)
  map_one' := rfl
  map_mul' _ _ := rfl

/-- At a fixed height and a given input the group acts directly on the
labels. The distinguished target acts by that input permutation. -/
def run (j : J) (p : Equiv.Perm (X j)) : controllers F e →* Equiv.Perm (X j) where
  toFun g := g.val j p
  map_one' := rfl
  map_mul' _ _ := rfl

variable [∀ j, Fintype (X j)] [∀ j, Nonempty (X j)]

def system {c : ℕ} (H : Factors F c) : Routing.PermSystem X (controllers F e) where
  World := ∀ j, Equiv.Perm (X j)
  read := read F e
  fixed g := ⟨fun j _ => g j, efficient_fixed F e g⟩
  read_fixed _ _ := rfl
  factor s g hg := by
    have hf (j : J) (p : Equiv.Perm (X j)) (x : X j) :
        (s j (g.val j p x)).1 = (s j x).1 := by
      let t := Function.update (fun j => (1 : Equiv.Perm (X j))) j p
      have he := hg t j x
      change (s j (g.val j (t j) x)).1 = _ at he
      simpa [t] using he
    obtain ⟨u, v, w, hu, hv, hw, he, hu', hv', hw'⟩ := Efficient.factor s H g.property hf
    exact ⟨⟨u, hu⟩, ⟨v, hv⟩, ⟨w, hw⟩, Subtype.ext he,
      fun t j => hu' j (t j), fun t j => hv' j (t j), fun t j => hw' j (t j)⟩

end Unification.OmegaNetworks.Compression.Coloring
end

/-!
# Efficient hops and local price tests for tagged routing

A member of the fixed hop menu computes its permutation from the
input permutation by a controller of near-linear size. Its groups
are fixed before the input is given.
-/

noncomputable section
namespace Unification.OmegaNetworks.Compression.Routing

open Spectral Coloring
open scoped Pointwise BigOperators Classical

structure Routes (F : Type) [Field F] (m : ℕ) where
  labels : ℕ → Type
  [finiteLabels : ∀ h, Fintype (labels h)]
  [inhabitedLabels : ∀ h, Nonempty (labels h)]
  size : ∀ h, 2 ^ h ≤ Fintype.card (labels h) ∧ Fintype.card (labels h) < 2 ^ (h + 1)
  embed : ∀ h, labels h ↪ Coloring.B (h + 1)
  base : ∀ h, Coloring.B h ↪ labels h
  initial : ∀ h i, (embed h (base h i)).val = i.val
  Plane : Type
  moves : Plane → Subgroup (controllers F embed)
  params : Parameters F moves (Coloring.target F embed)⁻¹
  overhead : ℕ
  groups : ∀ g ∈ params.core, ∀ h : ℕ, ∃ (A B : Type) (_ : Fintype A) (_ : Fintype B)
    (f : labels h ≃ A × B), Fintype.card B ≤ 2 ^ (h / m + overhead) ∧
      ∀ σ i, (f (g.val h σ i)).1 = (f i).1

attribute [instance] Routes.finiteLabels Routes.inhabitedLabels

variable {F : Type} [Field F] {m : ℕ}

abbrev Routes.onLabels (T : Routes F m) (h : ℕ) (σ : Equiv.Perm (T.labels h)) :
    MulAction (controllers F T.embed) (Coloring.B (h + 1)) :=
  MulAction.compHom _ ((Equiv.Perm.viaEmbeddingHom (T.embed h)).comp (Coloring.run F T.embed h σ))

abbrev Routes.action (T : Routes F m) (h : ℕ) (σ : Equiv.Perm (Coloring.B h)) :
    MulAction (controllers F T.embed) (Coloring.B (h + 1)) :=
  T.onLabels h (σ.viaEmbedding (T.base h))

end Unification.OmegaNetworks.Compression.Routing
end

/-!
# Computing the finite menu of routes

Pad a listed permutation by fixed points. For a fixed number of
controllers, parallel evaluation has near-linear size in the input.
-/

noncomputable section
namespace Unification.OmegaNetworks.Compression.Routing

open Coloring
open scoped Classical

private def extendWord : (h : ℕ) → Val (word h) → Val (word (h + 1))
  | 0, _ => (false, ())
  | h + 1, x => (x.1, extendWord h x.2)

private theorem extend_value (h : ℕ) (x : Val (word h)) :
    Lookup.value (h + 1) (extendWord h x) = Lookup.value h x := by
  induction h with
  | zero => rfl
  | succ h ih =>
    change _ + 2 * Lookup.value (h + 1) (extendWord h x.2) = _
    rw [ih]
    rfl

private theorem extend_bits (h : ℕ) (j : slots (word (h + 1))) :
    (∃ i : slots (word h), ∀ x, bits (word (h + 1)) (extendWord h x) j = bits (word h) x i) ∨
      ∀ x, bits (word (h + 1)) (extendWord h x) j = false := by
  induction h with
  | zero =>
    right
    cases j with
    | inl => exact fun _ => rfl
    | inr a => exact a.elim
  | succ h ih =>
    cases j with
    | inl a => exact .inl ⟨.inl a, fun _ => rfl⟩
    | inr j =>
      rcases ih j with ⟨i, hi⟩ | hi
      · exact .inl ⟨.inr i, fun x => hi x.2⟩
      · exact .inr (fun x => hi x.2)

private theorem lower_code (h : ℕ) (k : B h) :
    (Format.addr (h + 1)).code (lowerHalf h k) =
      bits (word (h + 1)) (extendWord h ((Control.index h).symm k)) := by
  apply (Control.decode (h + 1)).injective
  rw [show (Format.addr (h + 1)).code = (Control.decode (h + 1)).symm from rfl,
    Equiv.apply_symm_apply, Control.decode, Equiv.trans_apply, Equiv.symm_apply_apply]
  apply Fin.ext
  change k.val = Lookup.value _ (extendWord _ _)
  rw [extend_value]
  exact (Lookup.value_bits k.isLt).symm

private theorem cheap_inflate (F : Type) [Field F] (h : ℕ) :
    Cheap F (h + 1) (h + 1) (Perm h) (Perm (h + 1)) (inflate h) 2 := by
  let f := (Perm (h + 1)).code ∘ inflate h ∘ (Perm h).code.symm
  have hc : Install.Depends f 1 := by
    rintro ⟨a, b⟩
    have he (x) : f x (a, b) = (Format.addr (h + 1)).code (inflate h ((Perm h).code.symm x) a) b := rfl
    by_cases ha : a.val < 2 ^ h
    · let k : B h := ⟨a.val, ha⟩
      have he' (x) : f x (a, b) =
          bits (word (h + 1)) (extendWord h ((Control.index h).symm (((Perm h).code.symm x) k))) b := by
        rw [he, inflate, dite_eq_left ha, lower_code]
      rcases extend_bits h b with ⟨i, hi⟩ | hi
      · have hh (x) : f x (a, b) = x (k, i) := by
          rw [he', hi]
          exact congrFun ((Perm h).code.apply_symm_apply x) (k, i)
        refine ⟨{(k, i)}, by simp, fun x y hxy => ?_⟩
        rw [hh, hh, hxy _ (Finset.mem_singleton_self _)]
      · exact ⟨∅, by simp, fun _ _ _ => by rw [he', he', hi, hi]⟩
    · exact ⟨∅, by simp, fun _ _ _ => by rw [he, he, inflate, inflate, dite_eq_right ha, dite_eq_right ha]⟩
  refine ⟨_, hc.bnet F, ?_⟩
  change (Perm h).width + (Perm (h + 1)).width + ((Perm h).width + 34 * (Perm (h + 1)).width) ≤ _
  simp only [Perm, Format.width_vec, Format.width_addr]
  rw [Format.width_addr (h + 1)]
  have hh : 2 ^ h * h ≤ 2 ^ (h + 1) * (h + 1) := by gcongr <;> omega
  calc
    _ ≤ 37 * (2 ^ (h + 1) * (h + 1)) := by nlinarith only [hh]
    _ = 2 ^ (h + 1) * (37 * (h + 1)) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ (by nlinarith)

variable {F : Type} [Field F] {m : ℕ} (T : Routes F m)

theorem Routes.embed_base (h : ℕ) (i : B h) : T.embed h (T.base h i) = lowerHalf h i :=
  Fin.ext (T.initial _ _)

theorem Routes.pack_eq (h : ℕ) (π : Equiv.Perm (B h)) :
    pack (T.embed h) (π.viaEmbedding (T.base h)) = inflate h π := by
  funext a
  change (π.viaEmbedding (T.base h)).viaEmbedding (T.embed h) a = inflate h π a
  unfold inflate
  split
  · rename_i ha
    let i : B h := ⟨a, ha⟩
    have eq : a = T.embed h (T.base h i) := (Fin.ext (T.initial h i)).symm
    change _ = lowerHalf h (π i)
    rw [eq, Equiv.Perm.viaEmbedding_apply, Equiv.Perm.viaEmbedding_apply, T.embed_base]
  · rename_i ha
    by_cases he : a ∈ Set.range (T.embed h)
    · obtain ⟨b, rfl⟩ := he
      have hb : b ∉ Set.range (T.base h) := by
        rintro ⟨i, rfl⟩
        exact ha ((T.initial h i).trans_lt i.isLt)
      rw [Equiv.Perm.viaEmbedding_apply, Equiv.Perm.viaEmbedding_apply_of_notMem _ _ _ hb]
    · exact Equiv.Perm.viaEmbedding_apply_of_notMem _ _ _ he

theorem Routes.target_action (h : ℕ) (π : Equiv.Perm (B h)) (i : B (h + 1)) :
    (T.action h π).smul (Coloring.target F T.embed) i = inflate h π i :=
  congrFun (T.pack_eq h π) i

theorem Routes.controllers_net (t : ℕ) (f : B t → controllers F T.embed) :
    ∃ c : ℕ, ∀ h : ℕ, 2 ^ t ≤ h + 1 →
      ∃ v, Cheap F (h + 1) (h + 1) (Perm h) (.vec t (Perm (h + 1))) v c ∧
        ∀ π : Equiv.Perm (B h), ∀ i j, v π i j = (T.action h π).smul (f i) j := by
  have he (i : B t) : Efficient F T.embed (f i).val := (f i).property
  choose c hc using he
  let C := Finset.univ.sup c
  refine ⟨max 2 (C + 2) + 1, fun h ht => ?_⟩
  choose u hu hu' using fun i => hc i h
  have hall (i : B t) : Cheap F (h + 1) (h + 1) (Perm (h + 1)) (Perm (h + 1)) (u i) C :=
    (hu i).mono (Finset.le_sup (Finset.mem_univ i))
  refine ⟨_, (cheap_inflate F h).comp (Cheap.share u hall ht), ?_⟩
  intro π i j
  change u i (inflate h π) j = _
  rw [← T.pack_eq, hu']
  rfl

end Unification.OmegaNetworks.Compression.Routing
end
