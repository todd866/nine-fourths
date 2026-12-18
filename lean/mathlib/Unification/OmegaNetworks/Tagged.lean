-- SPDX-License-Identifier: Apache-2.0
-- Adapted to the local network namespace and list estimates.
import Unification.OmegaNetworks.Powers
import Unification.OmegaNetworks.Seed

/-!
# Tagged permutation tensors and their exterior positions

A verifier compares an array tagged by its input addresses with a proposed
permutation. The hardness predicate counts the vertices of an exact verifier.

## Reindexing individual wire positions

An arbitrary bijection of the exterior positions is a structural rewiring.
We pull out the requested bits one at a time, keeping track of the positions
of all remaining bits.
-/

namespace Unification.OmegaNetworks

abbrev slots : Wire → Type
  | .bit => Unit
  | .unit => Empty
  | .pair a b => slots a ⊕ slots b

instance slotsFintype : (a : Wire) → Fintype (slots a)
  | .bit => inferInstanceAs (Fintype Unit)
  | .unit => inferInstanceAs (Fintype Empty)
  | .pair a b =>
    letI := slotsFintype a
    letI := slotsFintype b
    inferInstanceAs (Fintype (slots a ⊕ slots b))

instance slotsDecidableEq : (a : Wire) → DecidableEq (slots a)
  | .bit => inferInstanceAs (DecidableEq Unit)
  | .unit => inferInstanceAs (DecidableEq Empty)
  | .pair a b =>
    letI := slotsDecidableEq a
    letI := slotsDecidableEq b
    inferInstanceAs (DecidableEq (slots a ⊕ slots b))

@[simp] theorem card_slots (a : Wire) : Fintype.card (slots a) = wd a := by
  induction a with
  | bit => rfl
  | unit => rfl
  | pair a b ha hb => simpa [slots, wd] using congrArg₂ (· + ·) ha hb

def bits : (a : Wire) → Val a ≃ (slots a → Bool)
  | .bit => ⟨fun x _ => x, fun f => f (), fun _ => rfl, fun _ => rfl⟩
  | .unit => ⟨fun _ => Empty.elim, fun _ => (), fun _ => rfl, fun _ => funext fun i => i.elim⟩
  | .pair a b => ((bits a).prodCongr (bits b)).trans
      (Equiv.sumPiEquivProdPi (fun _ : slots a ⊕ slots b => Bool)).symm

variable {a b : Wire}

def reindex (e : slots b ≃ slots a) (x : Val a) : Val b :=
  (bits b).symm (fun i => bits a x (e i))

@[simp] theorem bits_reindex (e : slots b ≃ slots a) (x : Val a) (i : slots b) :
    bits b (reindex e x) i = bits a x (e i) :=
  congrFun ((bits b).apply_symm_apply _) i

private theorem pluck (a : Wire) (i : slots a) :
    ∃ (b : Wire) (e : Unit ⊕ slots b ≃ slots a) (f : Val a → Val (.pair .bit b)),
      Rewire a (.pair .bit b) f ∧ e (.inl ()) = i ∧
        ∀ x j, bits (.pair .bit b) (f x) j = bits a x (e j) := by
  induction a with
  | bit =>
    refine ⟨.unit, Equiv.sumEmpty Unit Empty, _, .unit' _, rfl, ?_⟩
    intro x j
    cases j with
    | inl => rfl
    | inr k => exact k.elim
  | unit => exact i.elim
  | pair a b ha hb =>
    cases i with
    | inl i =>
      obtain ⟨c, e, f, hf, hi, he⟩ := ha i
      refine ⟨.pair c b, (Equiv.sumAssoc _ _ _).symm.trans (e.sumCongr (.refl _)),
        _, (hf.par (.id b)).comp (.assoc _ _ _), congrArg Sum.inl hi, ?_⟩
      rintro x (j | j | j)
      · exact he x.1 (.inl j)
      · exact he x.1 (.inr j)
      · rfl
    | inr i =>
      obtain ⟨c, e, f, hf, hi, he⟩ := hb i
      refine ⟨.pair c a, ((Equiv.sumAssoc _ _ _).symm.trans (e.sumCongr (.refl _))).trans
          (Equiv.sumComm _ _), _, (Rewire.swap a b).comp ((hf.par (.id a)).comp (.assoc _ _ _)),
        congrArg Sum.inr hi, ?_⟩
      rintro x (j | j | j)
      · exact he x.2 (.inl j)
      · exact he x.2 (.inr j)
      · rfl

private theorem matchRest {α β γ : Type} (e : Unit ⊕ α ≃ γ) (d : Unit ⊕ β ≃ γ)
    (h : d (.inl ()) = e (.inl ())) :
    ∃ q : α ≃ β, ∀ i, d (.inr (q i)) = e (.inr i) := by
  have ex (i : α) : ∃ j : β, d (.inr j) = e (.inr i) := by
    obtain ⟨_ | j, hj⟩ := d.surjective (e (.inr i))
    · cases e.injective (h.symm.trans hj)
    · exact ⟨j, hj⟩
  choose q hq using ex
  have bij : Function.Bijective q := by
    constructor
    · intro i j hij
      apply Sum.inr.inj
      apply e.injective
      rw [← hq, ← hq, hij]
    · intro j
      obtain ⟨_ | i, hi⟩ := e.surjective (d (.inr j))
      · cases d.injective (h.trans hi)
      · exact ⟨i, Sum.inr.inj (d.injective ((hq i).trans hi))⟩
  exact ⟨Equiv.ofBijective q bij, hq⟩

/-- Extract the requested bundle, retaining the remaining positions indexed by `α`. -/
private theorem extract (b : Wire) {a : Wire} {α : Type} (e : slots b ⊕ α ≃ slots a) :
    ∃ (c : Wire) (q : α ≃ slots c) (f : Val a → Val (.pair b c)),
      Rewire a (.pair b c) f ∧
      (∀ x i, bits b (f x).1 i = bits a x (e (.inl i))) ∧
      (∀ x i, bits c (f x).2 (q i) = bits a x (e (.inr i))) := by
  induction b generalizing a α with
  | unit =>
    exact ⟨a, (Equiv.emptySum Empty α).symm.trans e, _, (Rewire.unit' a).comp (.swap _ _),
      fun _ i => i.elim, fun _ _ => rfl⟩
  | bit =>
    obtain ⟨c, d, f, hf, hi, hd⟩ := pluck a (e (.inl ()))
    obtain ⟨q, hq⟩ := matchRest e d hi
    exact ⟨c, q, f, hf, fun x i => (hd x (.inl i)).trans (congrArg (bits a x) hi),
      fun x i => (hd x (.inr (q i))).trans (congrArg (bits a x) (hq i))⟩
  | pair b c hb hc =>
    obtain ⟨d, p, f, hf, hf₁, hf₂⟩ := hb ((Equiv.sumAssoc _ _ _).symm.trans e)
    obtain ⟨g, q, k, hk, hk₁, hk₂⟩ := hc p
    refine ⟨g, q, _, (hf.comp ((Rewire.id b).par hk)).comp (.assoc' _ _ _), ?_, ?_⟩
    · rintro x (i | i)
      · exact hf₁ x i
      · exact (hk₁ (f x).2 i).trans (hf₂ x (.inl i))
    · exact fun x i => (hk₂ (f x).2 i).trans (hf₂ x (.inr i))

private theorem empty_rewire (a : Wire) (h : slots a → Empty) :
    Rewire a .unit (fun _ => ()) := by
  induction a with
  | bit => exact (h ()).elim
  | unit => exact .id _
  | pair a b ha hb => exact ((ha (h ∘ Sum.inl)).par (hb (h ∘ Sum.inr))).comp (.unit _)

theorem rewire_reindex (e : slots b ≃ slots a) : Rewire a b (reindex e) := by
  obtain ⟨c, q, f, hf, hi, _⟩ := extract b ((Equiv.sumEmpty _ Empty).trans e)
  have he : reindex e = fun x => (f x).1 := by
    funext x
    apply (bits b).injective
    funext i
    rw [bits_reindex]
    exact (hi x i).symm
  rw [he]
  exact (hf.comp ((Rewire.id b).par (empty_rewire c q.symm))).comp (.unit b)

theorem Rewire.exists_of_width (h : wd a = wd b) :
    ∃ f, Rewire a b f ∧ Function.Injective f := by
  let e : slots b ≃ slots a := Fintype.equivOfCardEq (by simp [h])
  refine ⟨reindex e, rewire_reindex e, ?_⟩
  intro x y hxy
  apply (bits a).injective
  funext i
  simpa using congrArg (fun z => bits b z (e.symm i)) hxy

theorem Rewire.reindex_exists {f : Val a → Val b} (h : Rewire a b f) :
    ∃ e : slots b ≃ slots a, f = reindex e := by
  suffices ∃ e : slots b ≃ slots a, ∀ x i, bits b (f x) i = bits a x (e i) by
    obtain ⟨e, he⟩ := this
    refine ⟨e, funext fun x => (bits b).injective (funext fun i => ?_)⟩
    rw [bits_reindex, he]
  induction h with
  | id a => exact ⟨.refl _, fun _ _ => rfl⟩
  | swap a b => exact ⟨Equiv.sumComm _ _, by rintro x (i | i) <;> rfl⟩
  | assoc a b c => exact ⟨(Equiv.sumAssoc _ _ _).symm, by rintro x (i | i | i) <;> rfl⟩
  | assoc' a b c => exact ⟨Equiv.sumAssoc _ _ _, by rintro x ((i | i) | i) <;> rfl⟩
  | unit a => exact ⟨(Equiv.sumEmpty _ Empty).symm, fun _ _ => rfl⟩
  | unit' a =>
    refine ⟨Equiv.sumEmpty _ Empty, ?_⟩
    rintro x (i | i)
    · rfl
    · exact i.elim
  | comp _ _ ih ik =>
    obtain ⟨e, he⟩ := ih
    obtain ⟨d, hd⟩ := ik
    exact ⟨d.trans e, fun x i => (hd _ i).trans (he x (d i))⟩
  | par _ _ ih ik =>
    obtain ⟨e, he⟩ := ih
    obtain ⟨d, hd⟩ := ik
    refine ⟨e.sumCongr d, ?_⟩
    rintro x (i | i)
    · exact he x.1 i
    · exact hd x.2 i

end Unification.OmegaNetworks

section
/-! # Independent flags on a binary tree of records -/

namespace Unification.OmegaNetworks.Tagged

variable {a b c : Wire}

def mapRows (f : Val a → Val b) : (w : ℕ) → Val (tree w a) → Val (tree w b)
  | 0, x => f x
  | w + 1, x => (mapRows f w x.1, mapRows f w x.2)

def zipRows (f : Val a → Val b → Val c) :
    (w : ℕ) → Val (tree w a) → Val (tree w b) → Val (tree w c)
  | 0, x, y => f x y
  | w + 1, x, y => (zipRows f w x.1 y.1, zipRows f w x.2 y.2)

/-- A false flag retains a real record with weight minus one.
A true flag marks it as a dummy with weight one. -/
def sign (F : Type) [Field F] : (w : ℕ) → Val (tree w .bit) → F
  | 0, z => if z = true then 1 else -1
  | w + 1, z => sign F w z.1 * sign F w z.2

def tested (E : Val .bit → Val a → Val b) (w : ℕ) (A B : Val (tree w a))
    (z : Val (tree w .bit)) : Val (tree (w + 1) b) :=
  (mapRows (E false) w B, zipRows E w z A)

def permuted (F : Type) [Field F] (w : ℕ) (A B : Val (tree w a)) : F :=
  if (flatten w B).Perm (flatten w A) then 1 else 0

theorem length_flatten (w : ℕ) (x : Val (tree w a)) : (flatten w x).length = 2 ^ w := by
  induction w with
  | zero => rfl
  | succ w ih => simp [flatten, ih, pow_succ, mul_two]

theorem flatten_mapRows (f : Val a → Val b) (w : ℕ) (x : Val (tree w a)) :
    flatten w (mapRows f w x) = (flatten w x).map f := by
  induction w with
  | zero => rfl
  | succ w ih => simp only [flatten, mapRows, List.map_append, ih]

theorem mem_zipRows (f : Val a → Val b → Val c) (w : ℕ)
    (x : Val (tree w a)) (y : Val (tree w b)) {v : Val c}
    (h : v ∈ flatten w (zipRows f w x y)) :
    ∃ p ∈ flatten w x, ∃ q ∈ flatten w y, f p q = v := by
  induction w with
  | zero => exact ⟨x, by simp [flatten], y, by simp [flatten], (List.mem_singleton.mp h).symm⟩
  | succ w ih =>
    rcases List.mem_append.mp h with h | h
    · obtain ⟨p, hp, q, hq, he⟩ := ih _ _ h
      exact ⟨p, List.mem_append_left _ hp, q, List.mem_append_left _ hq, he⟩
    · obtain ⟨p, hp, q, hq, he⟩ := ih _ _ h
      exact ⟨p, List.mem_append_right _ hp, q, List.mem_append_right _ hq, he⟩

theorem nodup_zipRows (f : Val a → Val b → Val c)
    (hf : ∀ p q x y, f p x = f q y → x = y) (w : ℕ)
    (x : Val (tree w a)) (y : Val (tree w b)) (hy : (flatten w y).Nodup) :
    (flatten w (zipRows f w x y)).Nodup := by
  induction w with
  | zero => simp [flatten]
  | succ w ih =>
    obtain ⟨h₁, h₂, h₃⟩ := List.nodup_append.mp hy
    refine List.nodup_append.mpr ⟨ih _ _ h₁, ih _ _ h₂, ?_⟩
    intro u hu v hv he
    obtain ⟨p, _, i, hi, rfl⟩ := mem_zipRows f _ _ _ hu
    obtain ⟨q, _, j, hj, rfl⟩ := mem_zipRows f _ _ _ hv
    exact h₃ _ hi _ hj (hf _ _ _ _ he)

end Unification.OmegaNetworks.Tagged
end

section
/-! # The tagged permutation tensor -/

namespace Unification.OmegaNetworks.Tagged

abbrev row (w : ℕ) (a : Wire) := Wire.pair (word w) a

/-- Untagged input rows and tagged proposed output rows. -/
abbrev inputs (w : ℕ) (a : Wire) := Wire.pair (tree w a) (tree w (row w a))

/-- The binary addresses in order from zero to `2^w-1`. -/
def indices : (w : ℕ) → Val (tree w (word w))
  | 0 => ()
  | w + 1 =>
    (mapRows (a := word w) (b := word (w + 1)) (fun i => (false, i)) w (indices w),
     mapRows (a := word w) (b := word (w + 1)) (fun i => (true, i)) w (indices w))

theorem indices_nodup (w : ℕ) : (flatten w (indices w)).Nodup := by
  induction w with
  | zero => simp [flatten]
  | succ w ih =>
    simp only [indices, flatten, flatten_mapRows, List.nodup_append]
    refine ⟨ih.map (fun _ _ h => congrArg Prod.snd h), ih.map (fun _ _ h => congrArg Prod.snd h), ?_⟩
    intro x hx y hy
    obtain ⟨p, _, rfl⟩ := List.mem_map.mp hx
    obtain ⟨q, _, rfl⟩ := List.mem_map.mp hy
    exact fun h => Bool.false_ne_true (congrArg Prod.fst h)

def label {a : Wire} (w : ℕ) (x : Val (tree w a)) : Val (tree w (row w a)) :=
  zipRows (c := row w a) (fun y i => (i, y)) w x (indices w)

theorem label_nodup {a : Wire} (w : ℕ) (x : Val (tree w a)) :
    (flatten w (label w x)).Nodup :=
  nodup_zipRows _ (fun _ _ _ _ h => congrArg Prod.fst h) _ _ _ (indices_nodup w)

def tag (F : Type) [Field F] (w : ℕ) (a : Wire)
    (x : Val (inputs w a)) (_ : Val .unit) : F :=
  permuted F w (label w x.1) x.2

end Unification.OmegaNetworks.Tagged
end

/-! # Power-of-logarithm lower bound for verifying one permutation -/

namespace Unification.OmegaNetworks.Tagged
open Filter

/-- Only square payloads at powers of two are required. Count vertices
of exact trivalent networks. Any constant in the lower bound can be
absorbed by decreasing the positive exponent. -/
def Hard (F : Type) [Field F] : Prop :=
  ∃ σ : ℝ, 0 < σ ∧ ∀ᶠ w : ℕ in atTop, ∀ m,
    Net F (inputs w (word w)) .unit (tag F w (word w)) m →
    (2 : ℝ) ^ w * w * (w : ℝ) ^ σ ≤ m

end Unification.OmegaNetworks.Tagged
