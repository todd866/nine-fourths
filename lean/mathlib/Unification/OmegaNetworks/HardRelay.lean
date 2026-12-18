-- SPDX-License-Identifier: Apache-2.0
-- Adapted to the local network namespace and list estimates.
import Unification.OmegaNetworks.HardPlan
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Logic.Equiv.Fin.Basic

section
/-! # Exclusive prefix sums of modular addresses -/

namespace Unification.OmegaNetworks.BatchDescent

open Coloring Control

private def step (a : ℕ) (x : Val (.pair (word a) (word a))) :=
  (index a).symm (index a x.1 + index a x.2)

private theorem step_net (F : Type) [Field F] (a : ℕ) :
    DNet F (.pair (word a) (word a)) (word a) (step a) (10000 * (1 + a)) := by
  have k := numeric_add F a (.pair (word a) (word a)) (word a) (.refl _) (.refl _)
  convert k using 1
  funext x
  change step a x = (bits (word a)).symm ((Format.addr a).code
    (let p := (Format.pair (.addr a) (.addr a)).code.symm (bits (.pair (word a) (word a)) x); p.1 + p.2))
  rw [decode_pair]
  apply (bits _).injective
  rw [Equiv.apply_symm_apply, ← code_addr]
  simp [step]

private def scan (a : ℕ) :
    (n : ℕ) → Val (.pair (word a) (copies (word a) n)) → Val (copies (word a) n)
  | 0, _ => ()
  | n + 1, x => (x.1, scan a n (step a (x.1, x.2.1), x.2.2))

private theorem scan_net (F : Type) [Field F] (a n : ℕ) :
    DNet F (.pair (word a) (copies (word a) n)) (copies (word a) n)
      (scan a n) (a + 20000 * n * (1 + a)) := by
  induction n with
  | zero =>
    exact (DNet.discard F _).mono (by simp [wd])
  | succ n ih =>
    have k := (DNet.fst F (word a) (word a)).pair (step_net F a)
    refine ((k.plug ih).pre (.assoc' _ _ _)).mono ?_
    simp only [wd, wd_word]
    ring_nf
    omega

private theorem layout_scan (a n : ℕ) :
    ∃ L : Layout (word a) (copies (word a) n) (Fin n), ∀ u x j,
      index a (L.read (scan a n (u, x)) j) =
        index a u + ∑ i ∈ Finset.univ.filter (· < j), index a (L.read x i) := by
  induction n with
  | zero => exact ⟨⟨Equiv.equivEmpty _⟩, fun _ _ j => j.elim0⟩
  | succ n ih =>
    obtain ⟨L, hL⟩ := ih
    let M : Layout (word a) (copies (word a) (n + 1)) (Fin (n + 1)) :=
      ⟨((finSuccEquiv n).prodCongr (.refl _)).trans
        (optionProdEquiv.trans ((Equiv.refl _).sumCongr L.positions))⟩
    have h0 (x : Val (copies (word a) (n + 1))) : M.read x 0 = x.1 := by
      unfold Layout.read
      simp [M, bits]
    have hs (x : Val (copies (word a) (n + 1))) (i : Fin n) :
        M.read x i.succ = L.read x.2 i := by
      unfold Layout.read
      simp [M, bits]
    refine ⟨M, fun u x j => ?_⟩
    induction j using Fin.cases with
    | zero => simp [scan, h0]
    | succ i =>
      rw [Finset.sum_filter, Fin.sum_univ_succ]
      simp [scan, h0, hs, hL, step, Finset.sum_filter, add_assoc]

/-- Output the incoming accumulator at every position, then add the
current record modulo the address-space size. -/
theorem prefix_sum (F : Type) [Field F] (h a : ℕ) :
    Circuit F (.vec h (.addr a)) (.vec h (.addr a))
      (fun x j => ∑ i ∈ Finset.univ.filter (· < j), x i) (100000 * 2 ^ h * (1 + a)) := by
  let n := 2 ^ h
  let z := (index a).symm 0
  obtain ⟨L, hL⟩ := layout_scan a n
  have init := ((Lookup.const_net F (word a) z).par (DNet.id F (copies (word a) n))).pre
    ((Rewire.unit' _).comp (.swap _ _))
  have net := init.comp (scan_net F a n)
  refine Circuit.of_dnet L.positions L.positions (net.mono ?_) ?_
  · simp only [wd_word, wd_copies]
    have hn : 1 ≤ n := Nat.one_le_pow _ _ (by decide)
    change _ ≤ 100000 * n * (1 + a)
    nlinarith only [Nat.mul_le_mul_right a hn]
  · intro x
    funext ⟨i, k⟩
    have he := hL z x i
    rw [show index a z = 0 from (index a).apply_symm_apply _, zero_add] at he
    let y := scan a n (z, x)
    have hb := congrFun (code_addr a (L.read y i)) k
    rw [he] at hb
    unfold Layout.read at hb
    rw [Equiv.apply_symm_apply] at hb
    exact hb.symm

end Unification.OmegaNetworks.BatchDescent
end

section
/-! # The exterior bits of each stack stay together in ordered units -/

namespace Unification.OmegaNetworks.BatchDescent

variable {F A : Type} {S : Assembly.Scheme F} {r : S.format.obj} {z : ℕ}

/-- Each unit is one aligned interval of an exterior span. -/
def Strips (e : A × Fin z ≃ S.exposed r) : Prop :=
  ∀ i, ∃ (a : S.Span) (k : ℕ), ∀ t,
    (e (i, t)).val.1 = a ∧ (e (i, t)).val.2.val = t.val + z * k

theorem Strips.uniform {e : A × Fin z ≃ S.exposed r} (h : Strips e) (hz : 0 < z)
    (a : S.Span) (ha : S.peer r a = none) : z ∣ S.width r a := by
  by_cases hzero : S.width r a = 0
  · simp [hzero]
  let j : S.exposed r := ⟨⟨a, ⟨S.width r a - 1, by omega⟩⟩, ha⟩
  obtain ⟨⟨i, t⟩, he⟩ := e.surjective j
  obtain ⟨b, k, hk⟩ := h i
  have hb : a = b := by simpa only [he] using (hk t).1
  subst b
  have hl : S.width r a - 1 = t.val + z * k :=
    (congrArg (fun q : S.exposed r => q.val.2.val) he).symm.trans (hk t).2
  let u : Fin z := ⟨z - 1, by omega⟩
  have hr := (e (i, u)).val.2.isLt
  rw [(hk u).2, (hk u).1] at hr
  change z - 1 + z * k < S.width r a at hr
  exact ⟨k + 1, by rw [Nat.mul_succ]; have := t.isLt; omega⟩

end Unification.OmegaNetworks.BatchDescent
end

/-! # Exclusive address sums from short length fields -/

noncomputable section
namespace Unification.OmegaNetworks.BatchDescent

open Coloring Control Transcript Install

private def extend (a : ℕ) : (b : ℕ) → Val (word b) → Val (word (a + b))
  | 0, _ => Lookup.bits a 0
  | b + 1, x => (x.1, extend a b x.2)

private theorem value_extend (a b : ℕ) (x : Val (word b)) :
    Lookup.value (a + b) (extend a b x) = Lookup.value b x := by
  induction b with
  | zero => exact Lookup.value_bits (by positivity)
  | succ b ih =>
    change x.1.toNat + 2 * Lookup.value (a + b) (extend a b x.2) = _
    rw [ih]
    rfl

variable (F : Type) [Field F]

private theorem extend_net (a b : ℕ) : DNet F (word b) (word (a + b)) (extend a b) (a + b) := by
  induction b with
  | zero => exact (Lookup.const_net F (word a) _).mono (by simp)
  | succ b ih => exact ((DNet.id F .bit).par ih).mono (by simp [wd]; omega)

theorem widen {r j : ℕ} (hr : r ≤ j) :
    Circuit F (.addr r) (.addr j) (Fin.castLE (Nat.pow_le_pow_right (by decide : 0 < 2) hr)) j := by
  obtain ⟨a, rfl⟩ := Nat.exists_eq_add_of_le' hr
  apply Circuit.of_dnet (.refl _) (.refl _) (extend_net F a r)
  intro x
  simp only [Equiv.coe_refl, Function.comp_id]
  rw [decode_addr, ← code_addr]
  congr 1
  exact Fin.ext (value_extend a r x)

def offsets {r j : ℕ} (hr : r ≤ j) (h : ℕ) (x : B h → B r) (i : B h) : B j :=
  ∑ k ∈ Finset.univ.filter (· < i), Fin.castLE (Nat.pow_le_pow_right (by decide : 0 < 2) hr) (x k)

theorem offsets_net {r j : ℕ} (hr : r ≤ j) (h : ℕ) :
    Circuit F (.vec h (.addr r)) (.vec h (.addr j)) (offsets hr h) (100001 * 2 ^ h * (1 + j)) := by
  have H := (Circuit.map (h := h) _ (fun _ => widen F hr)).comp (prefix_sum F h j)
  exact H.mono (by ring_nf; omega)

private theorem val_sum {I : Type} {j : ℕ} (s : Finset I) (f : I → B j)
    (h : ∑ i ∈ s, (f i).val < 2 ^ j) : (∑ i ∈ s, f i).val = ∑ i ∈ s, (f i).val := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi] at h ⊢
    rw [Fin.val_add, ih (by omega), Nat.mod_eq_of_lt h]

theorem offsets_val {r j : ℕ} (hr : r ≤ j) (h : ℕ) (x : B h → B r) (i : B h)
    (hi : ∑ k ∈ Finset.univ.filter (· < i), (x k).val < 2 ^ j) :
    (offsets hr h x i).val = ∑ k ∈ Finset.univ.filter (· < i), (x k).val :=
  val_sum _ (fun k => Fin.castLE (Nat.pow_le_pow_right (by decide : 0 < 2) hr) (x k)) hi

variable {F} {X Y : Type} [Fintype Y] {u m n : ℕ} {L : Set (Table F)}

theorem precompute (hu : 3 ≤ u) {f : (X → Bool) → Y → Bool} {k : (Y → Bool) → F}
    (hf : BNet F f m) (hk : WideWeight F u L k n) : WideWeight F u L (k ∘ f) (4 * m + n) := by
  intro a ix
  let iy : Y ≃ slots (word (Fintype.card Y)) := Fintype.equivOfCardEq (by simp)
  obtain ⟨v, hv, net⟩ := DWide.of_dnet (L := L) hu (hf a _ ix iy)
  obtain ⟨t, ht, h⟩ := hk _ iy
  refine ⟨v + t, Nat.add_le_add hv ht, ?_⟩
  simpa only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true,
    Function.comp_def, Equiv.apply_symm_apply, Equiv.symm_apply_apply] using net.comp h

end Unification.OmegaNetworks.BatchDescent
end

/-!
# Relaying long headers inside bins

A short description selects the source header for each target row;
sources may be reused. Work on narrow vertical slices of the entire
bin. Lengths need not be divisible by the slice count.
-/

noncomputable section
namespace Unification.OmegaNetworks.BatchDescent
open Transcript Classical

variable {F G R L D X T P : Type} [Field F] [Fintype G] [Fintype R] [Fintype L]
    [Fintype D] [Fintype X] [Fintype T] [Fintype P]

def relay (read : (D → Bool) → R → Option R) (ctrl : G → D → X ⊕ Bool)
    (src : G → R → L → X ⊕ Bool) (x : X → Bool) (g : G) (i : R) (k : L) : Bool :=
  (read (Sum.elim x id ∘ ctrl g) i).elim false (fun t => Sum.elim x id (src g t k))

theorem relay_net {w j u : ℕ} (hj : w ≤ j) (hj' : j + 1 ≤ 2 * w) (hu : 3 ≤ u)
    (ha : 2 * 2 ^ (j + 1) * (2 * j + 2) ≤ u)
    (read : (D → Bool) → R → Option R) (ctrl : G → D → X ⊕ Bool)
    (src dst : G → R → L → X ⊕ Bool) (layout : L ↪ T × P)
    (hk : Fintype.card D + 2 * (Fintype.card R * Fintype.card P) < j)
    (hn : Fintype.card G * Fintype.card T ≤ 2 ^ j) :
    WideWeight F u (SortTables F w)
      (fun x => if ∀ g i k, Sum.elim x id (dst g i k) = relay read ctrl src x g i k then 1 else 0)
      (4 * Fintype.card X + 11000 * 2 ^ j * (1 + j)) := by
  let tape (tap : G → R → L → X ⊕ Bool) (a : G × T) (z : R × P) :=
    Function.extend layout (tap a.1 z.1) (fun _ => Sum.inr false) (a.2, z.2)
  let calls (a : G × T) := Sum.elim (ctrl a.1) (Sum.elim (tape src a) (tape dst a))
  let eqn (x : D ⊕ (R × P) ⊕ (R × P) → Bool) :=
    ∀ i k, x (.inr (.inr (i, k))) =
      (read (x ∘ Sum.inl) i).elim false (fun t => x (.inr (.inl (t, k))))
  let test x : F := if eqn x then 1 else 0
  have H := dictionary hj hj' hu ha
    (by simp only [Fintype.card_sum, Fintype.card_prod]; omega)
    (by simpa using hn) test calls
  convert H using 1
  funext x
  have arg (a : G × T) : eqn (Sum.elim x id ∘ calls a) ↔ ∀ i k,
      Sum.elim x id (tape dst a (i, k)) =
        (read (Sum.elim x id ∘ ctrl a.1) i).elim false (fun t => Sum.elim x id (tape src a (t, k))) :=
    Iff.rfl
  have valid : (∀ a, eqn (Sum.elim x id ∘ calls a)) ↔
      ∀ g i k, Sum.elim x id (dst g i k) = relay read ctrl src x g i k := by
    simp only [arg, relay]
    constructor
    · intro h g i k
      simpa only [tape, Prod.mk.eta, layout.injective.extend_apply] using
        h (g, (layout k).1) i (layout k).2
    · rintro h ⟨g, t⟩ i k
      by_cases he : (t, k) ∈ Set.range layout
      · obtain ⟨l, hl⟩ := he
        simpa only [tape, ← hl, layout.injective.extend_apply] using h g i l
      · have ht (f) (r) : tape f (g, t) (r, k) = .inr false :=
          Function.extend_apply' _ _ _ he
        simp only [ht, Sum.elim_inr, id_eq]
        cases read _ i <;> rfl
  simp only [← valid, test]
  by_cases h : ∀ a, eqn (Sum.elim x id ∘ calls a)
  · simp [h]
  · rw [ite_eq_right h, eq_comm]
    obtain ⟨a, ha⟩ := not_forall.mp h
    exact Finset.prod_eq_zero (Finset.mem_univ a) (ite_eq_right ha)

end Unification.OmegaNetworks.BatchDescent
end

/-!
# Recovering the ordered exterior units

An aligned equivalence on bits descends to an equivalence on units
without changing the within-unit index.
-/

noncomputable section
namespace Unification.OmegaNetworks.BatchDescent

variable {F A : Type} {S : Assembly.Scheme F} {r : S.format.obj} {z : ℕ}
    (hu : ∀ i j, Parts.Uniform (pattern S r i j) z)

def toOuter (x : outer S r z) (t : Fin z) : S.exposed r :=
  ⟨join S r z hu (x.val, t), x.property⟩

namespace Strips
variable {e : A × Fin z ≃ S.exposed r}

private theorem one (h : Strips e) (hz : 0 < z) (i : A) :
    ∃ a : outer S r z, ∀ t, e (i, t) = toOuter hu a t := by
  obtain ⟨s, k, hk⟩ := h i
  let last : Fin z := ⟨z - 1, by omega⟩
  have hl := (e (i, last)).val.2.isLt
  rw [(hk last).2, (hk last).1] at hl
  change z - 1 + z * k < S.width r s at hl
  have hd : k + 1 ≤ S.width r s / z := by
    apply (Nat.le_div_iff_mul_le hz).mpr
    rw [mul_comm, Nat.mul_add, Nat.mul_one]
    omega
  let w : units S r z := ⟨s.1.1, s.1.2.1, (s.1.2.2, s.2), ⟨k, hd⟩⟩
  have hv : S.peer r (unitSpan w) = none := by
    change S.peer r s = none
    rw [← (hk last).1]
    exact (e (i, last)).property
  refine ⟨⟨w, hv⟩, fun t => Subtype.ext ?_⟩
  refine Sigma.ext (hk t).1 ((Fin.heq_ext_iff (congrArg (S.width r) (hk t).1)).mpr ?_)
  exact (hk t).2

theorem segments (h : Strips e) (hz : 0 < z) :
    ∃ f : A ≃ outer S r z, ∀ i t, e (i, t) = toOuter hu (f i) t := by
  choose f hf using one hu h hz
  let t : Fin z := ⟨0, hz⟩
  have hi : Function.Injective f := by
    intro i j he
    have hh : e (i, t) = e (j, t) := by rw [hf, he, hf]
    exact congrArg Prod.fst (e.injective hh)
  have hs : Function.Surjective f := by
    intro b
    obtain ⟨⟨i, j⟩, he⟩ := e.surjective (toOuter hu b t)
    rw [hf] at he
    have hh := (join S r z hu).injective (congrArg Subtype.val he)
    exact ⟨i, Subtype.ext (congrArg Prod.fst hh)⟩
  exact ⟨Equiv.ofBijective f ⟨hi, hs⟩, hf⟩

end Strips
end Unification.OmegaNetworks.BatchDescent
end

/-!
# Placing host descriptors at their start offsets

A shared dictionary computes lengths. Exclusive prefix sums give
destinations; scattering checks the entire proposed output including
the blank positions. Arithmetic cannot wrap at a valid destination.
-/

noncomputable section
namespace Unification.OmegaNetworks.BatchDescent
open Coloring Control Transcript Install Classical

variable {F X D T : Type} [Field F] [Fintype X] [Fintype D] [Fintype T] {w j h u r : ℕ}

/-- A named array of binary addresses of width `j` bits. -/
abbrev Addresses (I : Type) [Fintype I] (j : ℕ) : Format :=
  ⟨I → B j, I × slots (word j),
    (Equiv.piCongrRight (fun _ => (Format.addr j).code)).trans (Equiv.curry _ _ _).symm⟩

private theorem cost_bound {M H I J w j r : ℕ} (hh : H ≤ J) (hi : I ≤ J)
    (hr : r ≤ j) (hj : j ≤ 2 * w) :
    8 * (M + H * r) + 9 * (4 * (M + H * r) + 11000 * J * (1 + j) +
      (4 * (M + (100001 * H * (1 + j) + 100000 * J * (1 + j))) + 10000 * (M + I * j + J * w))) ≤ 10 ^ 9 * (M + J * (1 + w)) := by
  have h₁ := Nat.mul_le_mul hh (hr.trans hj)
  have h₂ := Nat.mul_le_mul hh hj
  have h₃ := Nat.mul_le_mul_left J hj
  have h₄ := Nat.mul_le_mul hi hj
  ring_nf at *
  omega

/-- Compute destinations from the exclusive count offsets before
scattering a possibly different collection of records. -/
theorem scatter_with {I L : Type} [Fintype I] [Fintype L]
    (len : (D → Bool) → ℕ) (src : Fin (2 ^ h) → D → X ⊕ Bool) (data : I → L → X ⊕ Bool)
    (dst : T → L → X ⊕ Bool) (used : T → X ⊕ Bool) (name : T ↪ Fin (2 ^ j))
    (post : (B h → B j) → I → B j)
    (net : Circuit F (.vec h (.addr j)) (Addresses I j) post (100000 * 2 ^ j * (1 + j)))
    (hj : w ≤ j) (hj' : j + 1 ≤ 2 * w) (hu : 3 ≤ u) (ha : 2 * 2 ^ (2 * w) * (4 * w) ≤ u)
    (hd : Fintype.card D + r < j) (hH : 2 ^ h ≤ 2 ^ j)
    (hL : j + Fintype.card L + 2 ≤ 4 * w) (hsize : Fintype.card I + Fintype.card T ≤ 2 ^ j) :
    ∃ f : (X → Bool) → F, WideWeight F u (SortTables F w) f (10 ^ 9 * (Fintype.card X + 2 ^ j * (1 + w))) ∧
      ∀ (x : X → Bool) (e : I ↪ T) (p : B h → B j),
        (∀ i, len (Sum.elim x id ∘ src i) < 2 ^ r) →
        (∀ i, (p i).val = ∑ v ∈ Finset.univ.filter (· < i), len (Sum.elim x id ∘ src v)) →
        (∀ i, post p i = name (e i)) →
        f x = if (∀ v, Sum.elim x id (used v) = true ↔ v ∈ Set.range e) ∧
          ∀ v k, Sum.elim x id (dst v k) =
            Function.extend e (fun i => Sum.elim x id (data i k)) (fun _ => false) v
          then 1 else 0 := by
  have hr : r ≤ j := by omega
  let A := Format.vec h (.addr r)
  let Z := Addresses I j
  let ask (y : D → Bool) := bits (word r) (Lookup.bits r (len y))
  let lengths := applyRows ask src (Equiv.refl A.pins)
  have hu' : 2 * 2 ^ (j + 1) * (2 * j + 2) ≤ u := by
    refine le_trans ?_ ha
    exact Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) hj')) (by omega)
  have grab := transform (F := F) ask src (Equiv.refl A.pins) hj hj' hu hu'
    (by simpa using hd) (by simp; omega)
  let expand : X ⊕ Bool → (X ⊕ Z.pins) ⊕ Bool := Sum.map Sum.inl id
  let adr (i : I) (k : slots (word j)) : (X ⊕ Z.pins) ⊕ Bool := .inl (.inr (i, k))
  have hu'' : 2 * 2 ^ j * (4 * w) ≤ u := by
    refine le_trans ?_ ha
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (by omega)))
  obtain ⟨f, hf, he⟩ := scatter F (name.trans (index j).symm.toEmbedding) adr
    (fun i => expand ∘ data i) (fun i => expand ∘ dst i) (expand ∘ used) hj (by omega) hu hu''
    hL hsize
  let next := Z.code ∘ (post ∘ offsets hr h) ∘ A.code.symm
  let join (y : X ⊕ A.pins → Bool) := Sum.elim (y ∘ Sum.inl) (next (y ∘ Sum.inr))
  have step : BNet F join (Fintype.card X + (100001 * 2 ^ h * (1 + j) + 100000 * 2 ^ j * (1 + j))) :=
    (BNet.id F X).parallel ((offsets_net F hr h).comp net)
  have check := bind hu grab (precompute hu step hf)
  let run (x : X → Bool) := Sum.elim x (next (lengths x))
  refine ⟨f ∘ run, ?_, fun x e p hl hn hp => ?_⟩
  · intro a ix
    obtain ⟨q, hq, hnet⟩ := check a ix
    refine ⟨q, hq.trans ?_, hnet⟩
    simp only [Fintype.card_sum, A, Z, Fintype.card_prod, Fintype.card_fin, card_slots, wd_word]
    exact cost_bound hH (by omega) hr (by omega)
  · have hv (i) : (A.code.symm (lengths x) i).val = len (Sum.elim x id ∘ src i) := by
      change (index r ((bits (word r)).symm (ask (Sum.elim x id ∘ src i)))).val = _
      unfold ask
      rw [Equiv.symm_apply_apply]
      exact Lookup.value_bits (hl i)
    have hpos : offsets hr h (A.code.symm (lengths x)) = p := by
      funext i
      apply Fin.ext
      rw [offsets_val, hn]
      · simp only [hv]
      · simp only [hv, ← hn i]
        exact (p i).isLt
    have hok (i) : bits (word j) ((name.trans (index j).symm.toEmbedding) (e i)) =
        Sum.elim (run x) id ∘ adr i := by
      change bits (word j) ((index j).symm (name (e i))) =
        (Format.addr j).code (post (offsets hr h (A.code.symm (lengths x))) i)
      rw [hpos, hp]
      rfl
    have tap (i : X ⊕ Bool) : Sum.elim (run x) id (expand i) = Sum.elim x id i := by cases i <;> rfl
    simpa only [Function.comp_apply, tap] using he (run x) e hok

theorem short_scatter (len : (D → Bool) → ℕ) (src : Fin (2 ^ h) → D → X ⊕ Bool)
    (dst : T → D → X ⊕ Bool) (used : T → X ⊕ Bool) (name : T ↪ Fin (2 ^ j))
    (hj : w ≤ j) (hj' : j + 1 ≤ 2 * w) (hu : 3 ≤ u) (ha : 2 * 2 ^ (2 * w) * (4 * w) ≤ u)
    (hd : Fintype.card D + r < j) (hsize : 2 ^ h + Fintype.card T ≤ 2 ^ j) :
    ∃ f : (X → Bool) → F, WideWeight F u (SortTables F w) f (10 ^ 9 * (Fintype.card X + 2 ^ j * (1 + w))) ∧
      ∀ (x : X → Bool) (e : Fin (2 ^ h) ↪ T),
        (∀ i, len (Sum.elim x id ∘ src i) < 2 ^ r) →
        (∀ i, (name (e i)).val = ∑ v ∈ Finset.univ.filter (· < i), len (Sum.elim x id ∘ src v)) →
        f x = if (∀ v, Sum.elim x id (used v) = true ↔ v ∈ Set.range e) ∧
          ∀ v k, Sum.elim x id (dst v k) =
            Function.extend e (fun i => Sum.elim x id (src i k)) (fun _ => false) v
          then 1 else 0 := by
  have hH : 2 ^ h ≤ 2 ^ j := by omega
  have net : Circuit F (.vec h (.addr j)) (Addresses (B h) j) id (100000 * 2 ^ j * (1 + j)) := by
    refine (Circuit.id F (.vec h (.addr j))).mono ?_
    rw [Format.width_vec, Format.width_addr]
    have := Nat.mul_le_mul_right j hH
    ring_nf at this ⊢
    omega
  obtain ⟨f, hf, he⟩ := scatter_with len src src dst used name id net hj hj' hu ha hd hH
    (by omega) (by simpa using hsize)
  exact ⟨f, hf, fun x e hl hp => he x e (name ∘ e) hl hp (fun _ => rfl)⟩

end Unification.OmegaNetworks.BatchDescent
end

section
/-! # Binary addresses of consecutive port headers -/

namespace Unification.OmegaNetworks.BatchDescent.PackRows
open Coloring Install Control

private def clearLow (a : ℕ) : (r : ℕ) → Val (word (a + r)) → Val (word (a + r))
  | 0, x => x
  | r + 1, x => (false, clearLow a r x.2)

private theorem clear_val (a r : ℕ) (x : Val (word (a + r))) :
    Lookup.value (a + r) (clearLow a r x) = Lookup.value (a + r) x / 2 ^ r * 2 ^ r := by
  induction r with
  | zero => simp [clearLow]
  | succ r ih =>
    have hx : Lookup.value (a + (r + 1)) x / 2 = Lookup.value (a + r) x.2 := by
      change (x.1.toNat + 2 * Lookup.value (a + r) x.2) / 2 = _
      cases x.1 <;> simp
      omega
    rw [pow_succ', ← Nat.div_div_eq_div_mul, hx]
    change 0 + 2 * Lookup.value (a + r) (clearLow a r x.2) = _
    rw [ih]
    ring

variable (F : Type) [Field F]

private theorem clear_net (a r : ℕ) :
    DNet F (word (a + r)) (word (a + r)) (clearLow a r) (a + r) := by
  induction r with
  | zero => exact (DNet.id F (word a)).mono (by simp)
  | succ r ih =>
    exact ((DNet.table F .bit .bit (fun _ => false) (by decide)).par ih).mono (by omega)

private def high (r j : ℕ) (i : B j) : B j :=
  ⟨i.val / 2 ^ r * 2 ^ r, (Nat.div_mul_le_self ..).trans_lt i.isLt⟩

private theorem high_net {r j : ℕ} (hr : r ≤ j) :
    Circuit F (.addr j) (.addr j) (high r j) j := by
  obtain ⟨a, rfl⟩ := Nat.exists_eq_add_of_le' hr
  apply Circuit.of_dnet (.refl _) (.refl _) (clear_net F a r)
  intro x
  simp only [Equiv.coe_refl, Function.comp_id]
  rw [decode_addr, ← code_addr]
  congr 1
  exact Fin.ext (clear_val a r x)

/-- Double the bin stride, preserving the offset and adding the port number. -/
def portOffset {j : ℕ} (r k : ℕ) (i : B j) : B j :=
  i + high r j i + Fin.ofNat _ k

theorem portOffset_val {j : ℕ} (r k : ℕ) (i : B j) :
    (portOffset r k i).val = (i.val / 2 ^ r * (2 * 2 ^ r) + i.val % 2 ^ r + k) % 2 ^ j := by
  unfold portOffset
  simp only [Fin.val_add, Fin.val_ofNat, Nat.add_mod_mod, Nat.mod_add_mod, high]
  have := Nat.div_add_mod i.val (2 ^ r)
  congr 1
  nlinarith

private theorem port_net {r j : ℕ} (hr : r ≤ j) (k : ℕ) :
    Circuit F (.addr j) (.addr j) (portOffset r k) (30000 * (1 + j)) := by
  have fixed : Circuit F (.addr j) (.addr j) (fun _ => Fin.ofNat _ k) (2 * j) := by
    let c := (index j).symm (Fin.ofNat (2 ^ j) k)
    have h := (DNet.discard F (word j)).comp (Lookup.const_net F (word j) c)
    apply Circuit.of_dnet (.refl _) (.refl _) (h.mono (n := 2 * j) (by simp; omega))
    intro x
    rfl
  have h := ((Circuit.id F (.addr j)).pair (high_net F hr)).comp (numeric_add F j)
  exact ((h.pair fixed).comp (numeric_add F j)).mono (by simp; omega)

theorem portOffsets {r j h d : ℕ} (hr : r ≤ j) (hh : 2 ^ h ≤ 2 ^ j) (hd : 2 ^ h * d ≤ 2 ^ j) :
    Circuit F (.vec h (.addr j)) (Addresses (B h × Fin d) j)
      (fun x p => portOffset r p.2.val (x p.1)) (100000 * 2 ^ j * (1 + j)) := by
  let A := Format.vec h (.addr j)
  have one (i : Fin d) :
      Circuit F A A (fun x k => portOffset r i.val (x k)) (2 ^ h * (30000 * (1 + j))) :=
    Circuit.map _ (fun _ => port_net F hr i.val)
  let e : Fin d × A.pins ≃ (B h × Fin d) × slots (word j) :=
    (Equiv.prodAssoc _ _ _).symm.trans ((Equiv.prodComm _ _).prodCongr (.refl _))
  have net := (BNet.finite_share _ one).rename (.refl _) e
  refine net.mono ?_
  change A.width + Fintype.card (Fin d) * (5 * A.width + 2 ^ h * (30000 * (1 + j))) ≤ _
  rw [Fintype.card_fin, Format.width_vec, Format.width_addr]
  have h₁ := Nat.mul_le_mul_right j hh
  have h₂ := Nat.mul_le_mul_right j hd
  ring_nf at h₁ h₂ hd ⊢
  omega

end Unification.OmegaNetworks.BatchDescent.PackRows
end

/-!
# Scattering short and long headers into bins

Short headers use a bin stride of one half-bin. Long headers use the
full stride and one row per port. The packing inequalities exclude
modular wraparound in both address calculations.
-/

noncomputable section
namespace Unification.OmegaNetworks.BatchDescent.PackRows

open Coloring Transcript Classical

variable {X D L : Type} {h j w u r K m d cap : ℕ}

private def addressName {v : ℕ} (hk : K * v ≤ 2 ^ j) : Fin K × Fin v ↪ B j :=
  finProdFinEquiv.toEmbedding.trans (Fin.castLEEmb hk)

private theorem name_anchor (l : Inventory (2 ^ h) m d) (hs : ∀ i, size (l i) u ≤ 2 ^ r)
    (hk : bins l u (2 ^ r) ≤ K) (hab : K * 2 ^ r ≤ 2 ^ j) (i : B h) :
    (addressName hab (anchor l u (2 ^ r) K (Nat.two_pow_pos r) hs hk i)).val = start (counts l u) i :=
  Nat.mod_add_div _ _

private theorem length_bounds (l : Inventory (2 ^ h) m d) (hs : ∀ i, size (l i) u ≤ 2 ^ r)
    (v : B h → ℕ) (he : ∀ i, v i = counts l u i) :
    (∀ i, v i < 2 ^ (r + 1)) ∧ ∀ i, start (counts l u) i = ∑ k ∈ Finset.univ.filter (· < i), v k := by
  constructor
  · intro i
    rw [he]
    exact (hs i).trans_lt (pow_lt_pow_right₀ (by decide) (by omega))
  · intro i
    simp only [he]
    rfl

variable (F : Type) [Field F] [Fintype X] [Fintype D]

theorem anchor_scatter (len : (D → Bool) → ℕ) (src : B h → D → X ⊕ Bool)
    (dst : Anchor (2 ^ r) K → D → X ⊕ Bool) (used : Anchor (2 ^ r) K → X ⊕ Bool)
    (hj : w ≤ j) (hj' : j + 1 ≤ 2 * w) (hc : 3 ≤ cap) (ha : 2 * 2 ^ (2 * w) * (4 * w) ≤ cap)
    (hd : Fintype.card D + (r + 1) < j) (hsize : 2 ^ h + K * 2 ^ r ≤ 2 ^ j) :
    ∃ f : (X → Bool) → F, WideWeight F cap (SortTables F w) f (10 ^ 9 * (Fintype.card X + 2 ^ j * (1 + w))) ∧
      ∀ (x : X → Bool) (l : Inventory (2 ^ h) m d) (hs : ∀ i, size (l i) u ≤ 2 ^ r)
        (hk : bins l u (2 ^ r) ≤ K),
        (∀ i, len (Sum.elim x id ∘ src i) = counts l u i) →
        let e := anchor l u (2 ^ r) K (Nat.two_pow_pos r) hs hk
        f x = if (∀ v, Sum.elim x id (used v) = true ↔ v ∈ Set.range e) ∧
          ∀ v k, Sum.elim x id (dst v k) =
            Function.extend e (fun i => Sum.elim x id (src i k)) (fun _ => false) v
          then 1 else 0 := by
  have hab : K * 2 ^ r ≤ 2 ^ j := (Nat.le_add_left _ _).trans hsize
  obtain ⟨f, hf, he⟩ := short_scatter (F := F) len src dst used (addressName hab) hj hj' hc ha hd
    (by simpa only [Anchor, Address, B, Fintype.card_prod, Fintype.card_fin] using hsize)
  refine ⟨f, hf, fun x l hs hk hl => ?_⟩
  obtain ⟨small, offset⟩ := length_bounds l hs _ hl
  let e := anchor l u (2 ^ r) K (Nat.two_pow_pos r) hs hk
  have out := he x e small (fun i => (name_anchor l hs hk hab i).trans (offset i))
  refine out.trans ?_
  split <;> rfl

theorem port_scatter [Fintype L] (len : (D → Bool) → ℕ) (src : B h → D → X ⊕ Bool)
    (srcLong : B h × Fin d → L → X ⊕ Bool)
    (dst : Address (2 ^ r) K → L → X ⊕ Bool) (used : Address (2 ^ r) K → X ⊕ Bool)
    (hj : w ≤ j) (hj' : j + 1 ≤ 2 * w) (hc : 3 ≤ cap) (ha : 2 * 2 ^ (2 * w) * (4 * w) ≤ cap)
    (hd : Fintype.card D + (r + 1) < j) (hL : j + Fintype.card L + 2 ≤ 4 * w)
    (hsize : 2 ^ h * d + K * (2 * 2 ^ r) ≤ 2 ^ j) (hdpos : 0 < d) :
    ∃ f : (X → Bool) → F, WideWeight F cap (SortTables F w) f (10 ^ 9 * (Fintype.card X + 2 ^ j * (1 + w))) ∧
      ∀ (x : X → Bool) (l : Inventory (2 ^ h) m d) (hs : ∀ i, size (l i) u ≤ 2 ^ r)
        (hk : bins l u (2 ^ r) ≤ K),
        (∀ i, len (Sum.elim x id ∘ src i) = counts l u i) →
        let e := portAnchor l u (2 ^ r) K (Nat.two_pow_pos r) hs hk
        f x = if (∀ v, Sum.elim x id (used v) = true ↔ v ∈ Set.range e) ∧
          ∀ v k, Sum.elim x id (dst v k) =
            Function.extend e (fun i => Sum.elim x id (srcLong i k)) (fun _ => false) v
          then 1 else 0 := by
  have hrow : 2 ^ h * d ≤ 2 ^ j := (Nat.le_add_right _ _).trans hsize
  have hH : 2 ^ h ≤ 2 ^ j := (Nat.le_mul_of_pos_right _ hdpos).trans hrow
  have hab : K * (2 * 2 ^ r) ≤ 2 ^ j := (Nat.le_add_left _ _).trans hsize
  have hab' : K * 2 ^ r ≤ 2 ^ j := (Nat.mul_le_mul_left K (by omega)).trans hab
  have hp := portOffsets F (show r ≤ j by omega) hH hrow
  obtain ⟨f, hf, he⟩ := scatter_with len src srcLong dst used (addressName hab) _ hp hj hj' hc ha hd hH hL
    (by simpa only [Anchor, Address, B, Fintype.card_prod, Fintype.card_fin] using hsize)
  refine ⟨f, hf, fun x l hs hk hl => ?_⟩
  obtain ⟨small, offset⟩ := length_bounds l hs _ hl
  let pos (i : B h) := addressName hab' (anchor l u (2 ^ r) K (Nat.two_pow_pos r) hs hk i)
  let e := portAnchor l u (2 ^ r) K (Nat.two_pow_pos r) hs hk
  suffices ha : ∀ i, portOffset r i.2.val (pos i.1) = addressName hab (e i) by
    have out := he x e pos small (fun i => (name_anchor l hs hk hab' i).trans (offset i)) ha
    refine out.trans ?_
    split <;> rfl
  intro i
  apply Fin.ext
  rw [portOffset_val, show (pos i.1).val = _ from name_anchor l hs hk hab' i.1]
  have hv : (addressName hab (e i)).val =
      start (counts l u) i.1 / 2 ^ r * (2 * 2 ^ r) + start (counts l u) i.1 % 2 ^ r + i.2.val := by
    change (e i).2.val + (2 * 2 ^ r) * (e i).1.val = _
    obtain ⟨h₁, h₂⟩ := portAnchor_val l u (2 ^ r) K (Nat.two_pow_pos r) hs hk i
    rw [h₁, h₂]
    ring
  rw [← hv, Nat.mod_eq_of_lt (addressName hab (e i)).isLt]

end Unification.OmegaNetworks.BatchDescent.PackRows
end

/-!
# Long port descriptors with private anchor tapes

Scatter one descriptor per port to its anchor and relay it within
the bin. The activity bits and contents of every anchor are forced,
so summing over this intermediate tape has multiplicity one.
-/

noncomputable section
namespace Unification.OmegaNetworks.BatchDescent.PackRows
open Classical Transcript Coloring

variable {F X Y : Type} [Field F] [Fintype X] [Fintype Y] {m n cap : ℕ}

/-- Hide a witness tape that is uniquely determined on valid inputs. -/
theorem hide_unique {G : Set (Table F)} (hu : 3 ≤ cap) {f k : (X ⊕ Y → Bool) → F}
    (hf : WideWeight F cap G f m) (hk : WideWeight F cap G k n) :
    ∃ h, WideWeight F cap G h (8 * (Fintype.card X + Fintype.card Y) + 9 * (m + n)) ∧
      ∀ x y, (∀ z, f (Sum.elim x z) = if y = z then 1 else 0) → h x = k (Sum.elim x y) := by
  let jobs (b : Bool) := if b then f else k
  let costs (b : Bool) := if b then m else n
  have ready (b : Bool) : WideWeight F cap G (jobs b) (costs b) := by
    cases b
    · exact hk
    · exact hf
  have H := wide_sum jobs (fun _ => id) costs hu ready
  refine ⟨weightedSum jobs (fun _ => id), by simpa [costs] using H, ?_⟩
  intro x y h
  simp [weightedSum, jobs, h, ite_mul]

variable {Z D L T P : Type} {h r K d u j w : ℕ}
abbrev RelayRead (L : Type) (r : ℕ) := (L → Bool) → Fin (2 * 2 ^ r) → Option (Fin (2 * 2 ^ r))

def delivered (e : B h × Fin d ↪ Address (2 ^ r) K)
    (srcLong : B h × Fin d → Z → X ⊕ Bool) (read : RelayRead L r) (ctrl : Fin K → L → X ⊕ Bool)
    (x : X → Bool) (a : Address (2 ^ r) K) (k : Z) : Bool :=
  (read (Sum.elim x id ∘ ctrl a.1) a.2).elim false fun t =>
    Function.extend e (fun i => Sum.elim x id (srcLong i k)) (fun _ => false) (a.1, t)

def liftTap (t : X ⊕ Bool) : (X ⊕ Y) ⊕ Bool := Sum.map Sum.inl id t

omit [Fintype X] [Fintype Y] in
@[simp] theorem read_lift (x : X → Bool) (y : Y → Bool) (t : X ⊕ Bool) :
    Sum.elim (Sum.elim x y) id (liftTap t) = Sum.elim x id t := by cases t <;> rfl

omit [Fintype X] [Fintype Y] in
@[simp] theorem read_lift_fun (x : X → Bool) (y : Y → Bool) (f : T → X ⊕ Bool) :
    Sum.elim (Sum.elim x y) id ∘ liftTap ∘ f = Sum.elim x id ∘ f :=
  funext (fun _ => read_lift _ _ _)

private theorem bound {X Y w j : ℕ} (hj : j ≤ 2 * w) (hy : Y ≤ 2 ^ j * (4 * w + 1)) :
    8 * (X + Y) + 9 * (10 ^ 9 * (X + Y + 2 ^ j * (1 + w)) + (4 * (X + Y) + 11000 * 2 ^ j * (1 + j))) ≤
      10 ^ 12 * (X + 2 ^ j * (1 + w)) := by
  have := Nat.mul_le_mul_left (2 ^ j) hj
  ring_nf at *
  omega

theorem port_relay (F : Type) [Field F] [Fintype D] [Fintype Z] [Fintype L] [Fintype T] [Fintype P]
    (len : (D → Bool) → ℕ) (src : B h → D → X ⊕ Bool) (srcLong : B h × Fin d → Z → X ⊕ Bool)
    (read : RelayRead L r) (ctrl : Fin K → L → X ⊕ Bool)
    (dst : Address (2 ^ r) K → Z → X ⊕ Bool) (layout : Z ↪ T × P)
    (hj : w ≤ j) (hj' : j + 1 ≤ 2 * w) (hc : 3 ≤ cap) (ha : 2 * 2 ^ (2 * w) * (4 * w) ≤ cap)
    (hd : Fintype.card D + (r + 1) < j) (hL : j + Fintype.card Z + 2 ≤ 4 * w)
    (hsize : 2 ^ h * d + K * (2 * 2 ^ r) ≤ 2 ^ j) (hdpos : 0 < d)
    (hz : Fintype.card L + 2 * ((2 * 2 ^ r) * Fintype.card P) < j) (ht : K * Fintype.card T ≤ 2 ^ j) :
    ∃ f : (X → Bool) → F, WideWeight F cap (SortTables F w) f (10 ^ 12 * (Fintype.card X + 2 ^ j * (1 + w))) ∧
      ∀ (x : X → Bool) (l : Inventory (2 ^ h) m d) (hs : ∀ i, size (l i) u ≤ 2 ^ r)
        (hk : bins l u (2 ^ r) ≤ K),
        (∀ i, len (Sum.elim x id ∘ src i) = counts l u i) →
        f x = if ∀ v, Sum.elim x id ∘ dst v =
          delivered (portAnchor l u (2 ^ r) K (Nat.two_pow_pos r) hs hk) srcLong read ctrl x v
          then 1 else 0 := by
  let Y := Address (2 ^ r) K × Option Z
  let get (v : Address (2 ^ r) K) (k : Z) : (X ⊕ Y) ⊕ Bool := .inl (.inr (v, some k))
  let used (v : Address (2 ^ r) K) : (X ⊕ Y) ⊕ Bool := .inl (.inr (v, none))
  obtain ⟨t, ht₁, ht₂⟩ := port_scatter (m := m) (u := u) F len (fun i => liftTap ∘ src i)
    (fun i => liftTap ∘ srcLong i) get used hj hj' hc ha hd hL hsize hdpos
  have ha' : 2 * 2 ^ (j + 1) * (2 * j + 2) ≤ cap := le_trans
    (Nat.mul_le_mul (Nat.mul_le_mul_left 2 (Nat.pow_le_pow_right (by decide) hj')) (by omega)) ha
  have hnet := relay_net (F := F) hj hj' hc ha' read (fun i => liftTap ∘ ctrl i)
    (Function.curry get) (fun i j => liftTap ∘ dst (i, j)) layout (by simpa using hz) (by simpa using ht)
  obtain ⟨f, hf, he⟩ := hide_unique hc ht₁ hnet
  refine ⟨f, ?_, fun x l hs hk hl => ?_⟩
  · have hY : Fintype.card Y ≤ 2 ^ j * (4 * w + 1) := by
      simp only [Y, Address, Fintype.card_prod, Fintype.card_option, Fintype.card_fin]
      exact Nat.mul_le_mul (by omega) (by omega)
    intro a i
    obtain ⟨v, hv, he⟩ := hf a i
    refine ⟨v, hv.trans ?_, he⟩
    rw [Fintype.card_sum]
    exact bound (by omega) hY
  let e := portAnchor l u (2 ^ r) K (Nat.two_pow_pos r) hs hk
  let data (i : Address (2 ^ r) K) (k : Z) :=
    Function.extend e (fun j => Sum.elim x id (srcLong j k)) (fun _ => false) i
  let values : Y → Bool := fun p => p.2.elim (decide (p.1 ∈ Set.range e)) (data p.1)
  have unique (y : Y → Bool) : t (Sum.elim x y) = if values = y then 1 else 0 := by
    rw [ht₂ _ l hs hk (by simpa only [read_lift_fun] using hl)]
    simp only [used, get, Sum.elim_inl, Sum.elim_inr, Function.comp_apply, read_lift]
    congr 1
    apply propext
    constructor
    · rintro ⟨h₁, h₂⟩
      funext ⟨i, q⟩
      rcases q with _|k
      · exact Bool.eq_iff_iff.mpr (decide_eq_true_iff.trans (h₁ i).symm)
      · exact (h₂ i k).symm
    · rintro rfl
      exact ⟨fun _ => decide_eq_true_iff, fun _ _ => rfl⟩
  rw [he x values unique]
  simp only [relay, read_lift_fun, Function.comp_apply, read_lift, Function.curry_apply, get,
    Sum.elim_inl, Sum.elim_inr]
  congr 1
  exact propext ⟨fun h i => funext (h i.1 i.2), fun h i j => congrFun (h (i, j))⟩

end Unification.OmegaNetworks.BatchDescent.PackRows
end

/-!
# Matching active rows with multiplicity

An inactive row contributes no condition. Active rows can have
repeated identifiers, so compare the complete records as multisets.
-/

noncomputable section
namespace Unification.OmegaNetworks.BatchDescent.Exterior
open Finset Transcript
open scoped Classical

variable {A I J : Type} [Fintype I] [Fintype J]

def count (x : I → Option A) (a : A) : ℕ := ∑ i, if x i = some a then 1 else 0

def Match (x : I → Option A) (y : J → Option A) : Prop := ∀ a, count x a = count y a

theorem count_ofFn [DecidableEq A] [BEq A] [LawfulBEq A] {n : ℕ} (x : Fin n → A) (a : A) :
    (List.ofFn x).count a = ∑ i, if x i = a then 1 else 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.ofFn_succ, List.count_cons, Fin.sum_univ_succ, ih]
    simp [add_comm]

private theorem count_pad {k : ℕ} (e : I ↪ Fin k) (f : Fin k → ℕ)
    (zero : ∀ i, i ∉ Set.range e → f i = 0) :
    ∑ i, f i = ∑ i, f (e i) := by
  rw [← sum_subset (subset_univ (univ.image e)), sum_image e.injective.injOn]
  exact fun i _ h => zero i (by simpa using h)

private theorem paired_iff {h n : ℕ} (rec : Fin n → Val (Messages.row h 0)) :
    paired (List.ofFn rec) ↔
      ∀ z : Val (word h), (∑ i, if rec i = (true, false, z) then 1 else 0) =
        ∑ i, if rec i = (true, true, z) then 1 else 0 := by
  have eq (x y : Val (Messages.row h 0)) :
      Messages.reverse h 0 x = y ↔ x = Messages.reverse h 0 y :=
    (Messages.reverse_involutive h 0).eq_iff
  simp only [paired, List.map_ofFn, List.perm_iff_count, count_ofFn, Function.comp_apply, eq]
  constructor
  · intro H z
    exact H (true, true, z)
  · rintro H ⟨_|_, _|_, z⟩
    · rfl
    · rfl
    · exact (H z).symm
    · exact H z

def flag {A : Type} (v : Bool) (a : A) := if v then some a else none

private theorem pair_iff {h n : ℕ} (rec : Fin n → Val (Messages.row h 0))
    (e : I ⊕ J ↪ Fin n) (a : I → Bool) (b : J → Bool) (f : I → Val (word h))
    (g : J → Val (word h)) (hl : ∀ i, rec (e (.inl i)) = (a i, false, f i))
    (hr : ∀ i, rec (e (.inr i)) = (b i, true, g i))
    (off : ∀ i, i ∉ Set.range e → (rec i).1 = false) :
    paired (List.ofFn rec) ↔ Match (fun i => flag (a i) (f i)) (fun j => flag (b j) (g j)) := by
  rw [paired_iff]
  have sub (t : Bool) (z : Val (word h)) :
      (∑ i, if rec i = (true, t, z) then 1 else 0) =
        ∑ i, if rec (e i) = (true, t, z) then 1 else 0 := by
    refine count_pad e _ fun i hi => ite_eq_right ?_
    intro he
    exact Bool.false_ne_true ((off i hi).symm.trans (congrArg Prod.fst he))
  unfold Match count
  simp only [sub, Fintype.sum_sum_type, hl, hr]
  have hf (v : Bool) (x y : Val (word h)) : flag v x = some y ↔ v = true ∧ x = y := by
    cases v <;> simp [flag]
  simp only [Prod.mk.injEq, true_and, and_false, false_and, Bool.true_eq_false,
    Bool.false_eq_true, ite_false, sum_const_zero, zero_add, add_zero, hf]

variable {X : Type} [Fintype X]

/-- Each row has one activity bit followed by an arbitrary set of
named data bits. Taps may specify constants. -/
abbrev RowTap (X B : Type) := Option B → X ⊕ Bool

def RowTap.read {B : Type} (a : RowTap X B) (x : X → Bool) : Option (B → Bool) :=
  flag (Sum.elim x id (a none)) (fun b => Sum.elim x id (a (some b)))

/-- Two sorts check equality of multisets without any promise that the
active addresses provide a permutation. -/
theorem match_rows {F B : Type} [Field F] [Fintype B] {w j u : ℕ} {L : Set (Table F)}
    (ok : ∀ (_ : LinearOrder (Val (Messages.row (Fintype.card B) 0))),
      Fast F (Messages.row (Fintype.card B) 0) → sorter F (Messages.row (Fintype.card B) 0) j ∈ L)
    (hu : 3 ≤ u) (room : 2 * 2 ^ j * (Fintype.card B + 2) ≤ u) (width : Fintype.card B + 2 ≤ 4 * w)
    (n : Fintype.card I + Fintype.card J ≤ 2 ^ j)
    (f : I → RowTap X B) (g : J → RowTap X B) :
    WideWeight F u L (fun x => if Match (fun i => (f i).read x) (fun i => (g i).read x) then 1 else 0)
      (4 * Fintype.card X + 1000 * 2 ^ j * (1 + w)) := by
  let h := Fintype.card B
  let e : I ⊕ J ↪ Fin (2 ^ j) := Classical.choice (Function.Embedding.nonempty_of_card_le (by simpa using n))
  let p : slots (word h) ≃ B := Fintype.equivOfCardEq (by simp [h])
  let code : (B → Bool) ≃ Val (word h) := (p.symm.arrowCongr (.refl _)).trans (bits (word h)).symm
  let row (t : Bool) (r : RowTap X B) : slots (Messages.row h 0) → X ⊕ Bool :=
    Sum.elim (fun _ => r none) (Sum.elim (fun _ => .inr t) (fun j => r (some (p j))))
  let tap := Function.extend e (Sum.elim (row false ∘ f) (row true ∘ g)) (fun _ _ => .inr false)
  have H := packet_with F (H := h) (z := 0) ok hu room width tap
  convert H using 1
  funext x
  let recd (i : Fin (2 ^ j)) := (bits (Messages.row h 0)).symm (Sum.elim x id ∘ tap i)
  let a (t : RowTap X B) := Sum.elim x id (t none)
  let b (t : RowTap X B) := code (fun i => Sum.elim x id (t (some i)))
  have hl (i : I) : recd (e (.inl i)) = (a (f i), false, b (f i)) := by
    unfold recd tap
    rw [e.injective.extend_apply]
    rfl
  have hr (i : J) : recd (e (.inr i)) = (a (g i), true, b (g i)) := by
    unfold recd tap
    rw [e.injective.extend_apply]
    rfl
  have off i (hi : i ∉ Set.range e) : (recd i).1 = false := by
    unfold recd tap
    rw [Function.extend_apply' _ _ _ hi]
    rfl
  have he := pair_iff recd e _ _ _ _ hl hr off
  have hv (t : RowTap X B) (z : B → Bool) :
      flag (a t) (b t) = some (code z) ↔ t.read x = some z := by
    unfold RowTap.read flag a b
    split_ifs <;> simp
  have eq : paired (packetRows tap x) ↔ Match (fun i => (f i).read x) (fun i => (g i).read x) := by
    change paired (List.ofFn recd) ↔ _
    rw [he]
    unfold Match count
    constructor
    · intro hm z
      have hx := hm (code z)
      simp only [hv] at hx
      convert! hx using 1 <;> congr! 2
    · intro hm z
      obtain ⟨z, rfl⟩ := code.surjective z
      simp only [hv]
      convert! hm z using 1 <;> congr! 2
  simp only [eq]

end Unification.OmegaNetworks.BatchDescent.Exterior
end

/-!
# Canonical allocation to bands

A band has a fixed number of rows for one exterior name. Sort the
active data together with empty rows. The multiset fixes the entire
sorted band, so guessing it adds no multiplicity.
-/

noncomputable section
namespace Unification.OmegaNetworks.BatchDescent.Exterior
open Finset
open scoped Classical

variable {I J A B : Type} [Fintype I] [Fintype J]

theorem match_map (f : I → Option A) (g : J → Option A) (e : A ↪ B) :
    Match (fun i => (f i).map e) (fun j => (g j).map e) ↔ Match f g := by
  have same (x : Option A) (a : A) : x.map e = some (e a) ↔ x = some a := by
    cases x <;> simp
  unfold Match count
  constructor
  · intro h a
    simpa only [same] using h (e a)
  · intro h b
    by_cases hb : ∃ a, e a = b
    · obtain ⟨a, rfl⟩ := hb
      simpa only [same] using h a
    · have hn (x : Option A) : x.map e ≠ some b := by
        cases x with
        | none => simp
        | some a => exact fun h => hb ⟨a, Option.some.inj h⟩
      simp [hn]

theorem count_pos (f : I → Option A) (a : A) : 0 < count f a ↔ ∃ i, f i = some a := by
  simp only [count, sum_boole, Nat.cast_id, card_pos, filter_nonempty_iff, mem_univ, true_and]

/-- Match transfers any condition on the active records. -/
theorem Match.all {f : I → Option A} {g : J → Option A} (h : Match f g) (P : A → Prop) :
    (∀ i a, f i = some a → P a) ↔ (∀ j a, g j = some a → P a) := by
  have hh a : (∃ i, f i = some a) ↔ ∃ j, g j = some a := by rw [← count_pos, ← count_pos, h a]
  constructor
  · intro h j a he
    obtain ⟨i, hi⟩ := (hh a).mpr ⟨j, he⟩
    exact h i a hi
  · intro h i a he
    obtain ⟨j, hj⟩ := (hh a).mp ⟨i, he⟩
    exact h j a hj

private theorem zeros [Fintype A] (x : I → Option A) :
    (∑ i, if x i = none then 1 else 0) + (∑ a, count x a) = Fintype.card I := by
  unfold count
  rw [sum_comm, ← sum_add_distrib]
  trans ∑ _i : I, 1
  · apply sum_congr rfl
    intro i _
    cases x i <;> simp
  · simp

private theorem monotone_unique [Fintype A] [LinearOrder (Option A)] {n : ℕ}
    (x y : Fin n → Option A) (hx : Monotone x) (hy : Monotone y) (h : Match x y) : x = y := by
  apply List.ofFn_injective
  apply List.Perm.eq_of_pairwise' hx.sortedLE_ofFn.pairwise hy.sortedLE_ofFn.pairwise
  apply List.perm_iff_count.mpr
  intro a
  rw [count_ofFn, count_ofFn]
  cases a with
  | some a => exact h a
  | none =>
    have h₁ := zeros x
    have h₂ := zeros y
    have hs : count x = count y := funext h
    rw [hs] at h₁
    omega

theorem band [Fintype A] [LinearOrder (Option A)] (x : I → Option A) (n : ℕ)
    (cap : (univ.filter fun i => x i ≠ none).card ≤ n) :
    ∃! y : Fin n → Option A, Monotone y ∧ Match x y := by
  let live := univ.filter fun i => x i ≠ none
  obtain ⟨e⟩ : Nonempty (↥live ↪ Fin n) :=
    Function.Embedding.nonempty_of_card_le (by simpa only [Fintype.card_coe, Fintype.card_fin] using cap)
  let z := Function.extend e (fun i => x i.val) (fun _ => none)
  have he : Match x z := by
    intro a
    unfold count
    rw [← sum_subset (subset_univ live), ← sum_subset (subset_univ (univ.image e))]
    · rw [sum_image e.injective.injOn, ← sum_coe_sort live]
      exact sum_congr rfl fun i _ => by rw [show z (e i) = x i.val from e.injective.extend_apply _ _ _]
    · intro i _ hi
      rw [show z i = none from Function.extend_apply' _ _ _ (by simpa using hi)]
      rfl
    · intro i _ hi
      have : x i = none := by simpa [live] using hi
      simp [this]
  let y := z ∘ Tuple.sort z
  have hy : Match x y := fun a => (he a).trans
    (Equiv.sum_comp (Tuple.sort z) (fun i => if z i = some a then 1 else 0)).symm
  exact ⟨y, ⟨Tuple.monotone_sort z, hy⟩, fun w hw =>
    monotone_unique _ _ hw.1 (Tuple.monotone_sort z) (fun a => (hw.2 a).symm.trans (hy a))⟩

def label (f : I → Option J) (x : I → A) (i : I) := (f i).map (fun j => (j, x i))
def names {n : ℕ} (y : J → Fin n → Option A) (p : J × Fin n) := (y p.1 p.2).map (Prod.mk p.1)

theorem by_name {n : ℕ} (f : I → Option J) (x : I → A) (y : J → Fin n → Option A) :
    Match (label f x) (names y) ↔
      ∀ j, Match (fun i => if f i = some j then some (x i) else none) (y j) := by
  have first (j : J) (a : A) : count (label f x) (j, a) =
      count (fun i => if f i = some j then some (x i) else none) a := by
    unfold count label
    refine sum_congr rfl fun i _ => ?_
    cases he : f i with
    | none => simp [he]
    | some k => by_cases hk : k = j <;> simp [he, hk]
  have second (j : J) (a : A) : count (names y) (j, a) = count (y j) a := by
    unfold count names
    rw [Fintype.sum_prod_type, sum_eq_single j]
    · exact sum_congr rfl fun t _ => by cases y j t <;> simp
    · intro k _ hk
      exact sum_eq_zero fun t _ => by cases y k t <;> simp [hk]
    · simp
  unfold Match
  simp only [Prod.forall, first, second]

/-- Padding and monotonicity remove any selector multiplicity. -/
theorem bands [Fintype A] [LinearOrder (Option A)] (f : I → Option J) (x : I → A) (n : ℕ)
    (cap : ∀ j, count f j ≤ n) :
    ∃! y : J → Fin n → Option A, (∀ j, Monotone (y j)) ∧ Match (label f x) (names y) := by
  have each (j : J) := band (fun i => if f i = some j then some (x i) else none) n
    (by simpa [count, sum_boole] using cap j)
  choose y hy uniq using each
  exact ⟨y, ⟨fun j => (hy j).1, (by_name f x y).mpr fun j => (hy j).2⟩,
    fun t ht => funext fun j => uniq j _ ⟨ht.1 j, (by_name _ _ _).mp ht.2 j⟩⟩

end Unification.OmegaNetworks.BatchDescent.Exterior
end

/-! # Canonical Boolean encoding of a band and the adjacent-row check -/

noncomputable section
namespace Unification.OmegaNetworks.BatchDescent.Exterior
open Finset Transcript
open scoped Classical

variable {F X Y B I J : Type} [Field F]

def encode (s : Option (B → Bool)) : Option B → Bool
  | none => s.isSome
  | some i => (s.getD (fun _ => false)) i

def decode (f : Option B → Bool) : Option (B → Bool) :=
  if f none then some (fun i => f (some i)) else none

@[simp] theorem decode_encode (s : Option (B → Bool)) : decode (encode s) = s := by
  cases s <;> rfl

abbrev Store (J : Type) (n : ℕ) (B : Type) := J × Fin n × Option B

def line {n : ℕ} (z : Store J n B → Bool) (j : J) (i : Fin n) (p : Option B) := z (j, i, p)

def data {n : ℕ} (z : Store J n B → Bool) (j : J) (i : Fin n) := decode (line z j i)

def Canonical [LinearOrder (Option (B → Bool))] {n : ℕ} (z : Store J n B → Bool) : Prop :=
  (∀ j i, line z j i = encode (data z j i)) ∧ ∀ j, Monotone (data z j)

theorem unique_store [Fintype B] [LinearOrder (Option (B → Bool))] [Fintype I] [Fintype J]
    (f : I → Option J) (x : I → B → Bool) (n : ℕ) (cap : ∀ j, count f j ≤ n) :
    ∃! z : Store J n B → Bool, Canonical z ∧ Match (label f x) (names (data z)) := by
  obtain ⟨y, ⟨hm, hp⟩, uniq⟩ := bands f x n cap
  let z (u : Store J n B) := encode (y u.1 u.2.1) u.2.2
  have eq : data z = y := funext fun j => funext fun i => decode_encode _
  refine ⟨z, ?_, ?_⟩
  · change Canonical z ∧ Match _ (names (data z))
    unfold Canonical
    rw [eq]
    exact ⟨⟨fun _ _ => rfl, hm⟩, hp⟩
  · intro t ht
    have he := uniq _ ⟨ht.1.2, ht.2⟩
    funext ⟨j, i, p⟩
    have := ht.1.1 j i
    rw [he] at this
    exact congrFun this p

private def next {n : ℕ} (k : Fin n) : Fin n :=
  if h : k.val + 1 < n then ⟨k.val + 1, h⟩ else k

private theorem monotone {A : Type} [Preorder A] {n : ℕ} (f : Fin n → A) :
    Monotone f ↔ ∀ i, f i ≤ f (next i) := by
  refine ⟨fun h i => h ?_, fun h => ?_⟩
  · unfold next
    split <;> simp [Fin.le_def]
  cases n with
  | zero => exact fun i => i.elim0
  | succ n =>
    apply Fin.monotone_iff_le_succ.mpr
    intro i
    have he : next i.castSucc = i.succ := by ext; simp [next]
    rw [← he]
    exact h _

theorem all_flags [Fintype I] (p : I → Prop) [DecidablePred p] :
    (∏ i, if p i then (1 : F) else 0) = if ∀ i, p i then 1 else 0 := by
  by_cases h : ∀ i, p i
  · simp [h]
  · rw [ite_eq_right h]
    obtain ⟨i, hi⟩ := not_forall.mp h
    exact prod_eq_zero (mem_univ i) (ite_eq_right hi)

variable [Fintype X] [Fintype B] [LinearOrder (Option (B → Bool))] [Fintype J]

/-- Verify canonical order and inactive padding by overlapping pairs of
rows. The dictionary needs no name bits. -/
theorem check_store {w j u n : ℕ} (tap : Store J n B → X) (hj : w ≤ j) (hj' : j + 1 ≤ 2 * w)
    (hu : 3 ≤ u) (ha : 2 * 2 ^ (j + 1) * (2 * j + 2) ≤ u)
    (small : 2 * (Fintype.card B + 1) < j) (rows : Fintype.card J * n ≤ 2 ^ j) :
    WideWeight F u (Allowed F w) (fun x => if Canonical (x ∘ tap) then 1 else 0)
      (4 * Fintype.card X + 11000 * 2 ^ j * (1 + j)) := by
  let : LE (Option (B → Bool)) := (inferInstance : LinearOrder (Option (B → Bool))).toLE
  let test (a b : Option B → Bool) := a = encode (decode a) ∧ decode a ≤ decode b
  let f (x : Option B ⊕ Option B → Bool) : F :=
    if test (x ∘ Sum.inl) (x ∘ Sum.inr) then 1 else 0
  let read (i : J × Fin n) : Option B ⊕ Option B → X ⊕ Bool :=
    Sum.elim (fun k => .inl (tap (i.1, i.2, k))) (fun k => .inl (tap (i.1, next i.2, k)))
  have h := dictionary hj hj' hu ha (by simpa [two_mul] using small)
    (by simpa using rows) f read
  have eq (x : X → Bool) : (∏ i, f (Sum.elim x id ∘ read i)) =
      if Canonical (x ∘ tap) then 1 else 0 := by
    let z := x ∘ tap
    have eq (i : J × Fin n) : f (Sum.elim x id ∘ read i) =
        if test (line z i.1 i.2) (line z i.1 (next i.2)) then 1 else 0 := rfl
    simp_rw [eq]
    rw [all_flags]
    simp only [Prod.forall, test, forall_and, Canonical, monotone, data, z]
  simp_rw [eq] at h
  intro a i
  obtain ⟨v, hv, hnet⟩ := h a i
  exact ⟨v, hv, hnet.mono le_rfl sort_allowed⟩

end Unification.OmegaNetworks.BatchDescent.Exterior
end

/-! # Soundness of checking an exterior band against its original stacks -/

noncomputable section
namespace Unification.OmegaNetworks.BatchDescent.Exterior
open Finset
open scoped Classical

variable {I J S Q A B : Type} [Fintype I] [Fintype J]

private theorem sum_active [Fintype A] (x : I → Option A) (f : Option A → ℕ) (hf : f none = 0) :
    (∑ i, f (x i)) = ∑ a, count x a * f (some a) := by
  simp only [count, sum_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  cases x i <;> simp [hf, ite_mul]

/-- Expand active records into their active slots. -/
def flatten (f : A → Q → Option B) (x : I → Option A) (i : I × Q) :=
  (x i.1).bind fun a => f a i.2

theorem Match.flatten [Fintype Q] [Fintype A] {x : I → Option A} {y : J → Option A}
    (h : Match x y) (f : A → Q → Option B) :
    Match (flatten f x) (flatten f y) := by
  intro b
  let wt (a : Option A) := ∑ q, if a.bind (fun v => f v q) = some b then 1 else 0
  have zero : wt none = 0 := by simp [wt]
  simp only [count, Fintype.sum_prod_type]
  change ∑ i, wt (x i) = ∑ j, wt (y j)
  rw [sum_active x wt zero, sum_active y wt zero]
  exact sum_congr rfl fun a _ => congrArg (· * wt (some a)) (h a)

theorem originals [Fintype S] (src : S → A) (keys : I → Option S) (payload : I → A)
    (unique : ∀ s, ∃! i, keys i = some s) :
    Match (fun s => some (s, src s)) (label keys payload) ↔
      ∀ i s, keys i = some s → payload i = src s := by
  constructor
  · intro h i s hi
    have ht := (h.all (fun k => k.2 = src k.1)).mp (by intro j _ he; cases he; rfl)
    exact ht i (s, payload i) (by simp [label, hi])
  · intro h
    rintro ⟨s, a⟩
    obtain ⟨i, hi, hu⟩ := unique s
    unfold count
    rw [sum_eq_single s, sum_eq_single i]
    · simp [label, hi, h i s hi]
    · intro j _ hn
      apply ite_eq_right
      intro he
      have hj : keys j = some s := by
        simpa [label, Function.comp_def] using congrArg (Option.map Prod.fst) he
      exact hn (hu j hj)
    · simp
    · intro t _ ht; simp [ht]
    · simp

abbrev Body (Q K P : Type) := Q × (Option K ⊕ P)

def stackRead {K P : Type} (x : Body Q K P → Bool) (q : Q) : Option (K ⊕ P → Bool) :=
  if x (q, .inl none) then some (Sum.elim (fun i => x (q, .inl (some i))) (fun i => x (q, .inr i)))
    else none

def concat {K P : Type} (code : A ↪ (K → Bool)) : A × (P → Bool) ↪ (K ⊕ P → Bool) where
  toFun x := Sum.elim (code x.1) x.2
  inj' _ _ h := Prod.ext (code.injective (congrArg (· ∘ Sum.inl) h)) (congrArg (· ∘ Sum.inr) h)

variable {K P : Type} [Fintype S] [Fintype Q] [Fintype K] [Fintype P] {n : ℕ}

/-- Input locations are known only through the descriptors on the
active internal rows. No addresses of padding stacks are required. -/
theorem compare (f : I → Option J) (g : I → Q → Option S)
    (cover : ∀ j s, ∃! i : I × Q, f i.1 = some j ∧ g i.1 i.2 = some s)
    (code : S ↪ (K → Bool)) (src : J → S → P → Bool)
    (x : I → Body Q K P → Bool)
    (ok : ∀ i j, f i = some j → ∀ q, stackRead (x i) q =
      (g i q).map (fun s => concat code (s, fun p => x i (q, .inr p))))
    (y : J → Fin n → Option (Body Q K P → Bool)) (copied : Match (label f x) (names y)) :
    (∀ j, Match (fun s => some (concat code (s, src j s))) (flatten stackRead (y j))) ↔
      ∀ i j q s, f i = some j → g i q = some s → (fun p => x i (q, .inr p)) = src j s := by
  have each (j : J) : Match (fun s => some (concat code (s, src j s))) (flatten stackRead (y j)) ↔
      ∀ i q s, f i = some j → g i q = some s → (fun p => x i (q, .inr p)) = src j s := by
    let key (t : I × Q) := if f t.1 = some j then g t.1 t.2 else none
    let pay (t : I × Q) (p : P) := x t.1 (t.2, .inr p)
    have hit (a : I × Q) (s : S) : key a = some s ↔ f a.1 = some j ∧ g a.1 a.2 = some s := by
      unfold key; split_ifs <;> simp_all
    have uniq (s : S) : ∃! a, key a = some s := by simpa only [hit] using cover j s
    have eq : flatten stackRead (fun i => if f i = some j then some (x i) else none) =
        fun i => (label key pay i).map (concat code) := by
      funext ⟨i, q⟩
      by_cases hi : f i = some j
      · simp only [flatten, label, key, ite_eq_left hi, Option.bind_some, ok _ _ hi, Option.map_map]
        rfl
      · simp [flatten, label, key, hi]
    have he := ((by_name f x y).mp copied j).flatten stackRead
    rw [eq] at he
    change Match (fun s => (some (s, src j s)).map (concat code)) _ ↔ _
    have transfer (p : S → Option (K ⊕ P → Bool)) :
        Match p (flatten stackRead (y j)) ↔ Match p (fun i => (label key pay i).map (concat code)) :=
      ⟨fun h a => (h a).trans (he a).symm, fun h a => (h a).trans (he a)⟩
    rw [transfer, match_map, originals _ _ _ uniq]
    simp only [hit, Prod.forall, and_imp, pay]
  exact ⟨fun h i j => (each j).mp (h j) i, fun h j => (each j).mpr (fun i => h i j)⟩

end Unification.OmegaNetworks.BatchDescent.Exterior
end

/-!
# Supplying exterior addresses from ordinary port headers

Only an active exterior row needs its original name. Its stack
addresses live inside its short descriptor, in the same order as
the payloads. A long sort puts all such descriptors in fixed bands.
-/

noncomputable section
namespace Unification.OmegaNetworks.BatchDescent.Exterior
open Transcript
open scoped Classical

structure Input (X I J S Q N K P : Type) where
  names : J ↪ (N → Bool)
  keys : S ↪ (K → Bool)
  header : I → RowTap X N
  body : I → Body Q K P → X ⊕ Bool
  source : J → S → P → X

namespace Input
variable {X I J S Q N K P : Type} (A : Input X I J S Q N K P)


def payload (x : X → Bool) (i : I) := Sum.elim x id ∘ A.body i

variable [Fintype I] {n : ℕ}

structure Valid (n : ℕ) (x : X → Bool) (f : I → Option J) (id : I → Q → Option S) : Prop where
  names : ∀ i, (A.header i).read x = (f i).map A.names
  stack : ∀ i j, f i = some j → ∀ q, stackRead (A.payload x i) q =
    (id i q).map (fun s => concat A.keys (s, fun p => A.payload x i (q, .inr p)))
  cover : ∀ j s, ∃! a : I × Q, f a.1 = some j ∧ id a.1 a.2 = some s
  cap : ∀ j, count f j ≤ n

def Supplied (x : X → Bool) (f : I → Option J) (id : I → Q → Option S) : Prop :=
  ∀ i j q s, f i = some j → id i q = some s →
    (fun p => A.payload x i (q, .inr p)) = x ∘ A.source j s

variable [Fintype J] [Fintype Q] [Fintype N] [Fintype K] [Fintype P] [Fintype X]
  {F : Type} [Field F] {j w u : ℕ}

local notation "Z" => Store J n (Body Q K P)
local notation "B" => N ⊕ Body Q K P

theorem long_sort (hu : 3 ≤ u) (hj : w ≤ j) (hj' : j ≤ 2 * w)
    (room : 2 * 2 ^ j * (Fintype.card B + 2) ≤ u)
    (hb : w ≤ Fintype.card B + 2) (hw : Fintype.card B + 2 ≤ 4 * w)
    (hn : Fintype.card I + Fintype.card J * n ≤ 2 ^ j) :
    ∃ f : (X ⊕ Z → Bool) → F,
      WideWeight F u (Allowed F w) f (4 * Fintype.card (X ⊕ Z) + 1000 * 2 ^ j * (1 + w)) ∧
      ∀ (x : X → Bool) (own : I → Option J),
        (∀ i, (A.header i).read x = (own i).map A.names) → ∀ z : Z → Bool,
        f (Sum.elim x z) = if Match (label own (A.payload x)) (Exterior.names (data z)) then 1 else 0 := by
  let left (i : I) : RowTap (X ⊕ Z) B
    | none => Sum.map Sum.inl id (A.header i none)
    | some (.inl k) => Sum.map Sum.inl id (A.header i (some k))
    | some (.inr k) => Sum.map Sum.inl id (A.body i k)
  let right (q : J × Fin n) : RowTap (X ⊕ Z) B
    | none => .inl (.inr (q.1, q.2, none))
    | some (.inl k) => .inr (A.names q.1 k)
    | some (.inr k) => .inl (.inr (q.1, q.2, some k))
  let a := Messages.row (Fintype.card B) 0
  have ha : wd a = Fintype.card B + 2 := wd_word _
  have ok (o : LinearOrder (Val a)) (hf : Fast F a) : sorter F a j ∈ Allowed F w :=
    .inl ⟨j, a, o, hf, hj, hj', hb.trans_eq ha.symm, ha.le.trans hw, rfl⟩
  have h := match_rows ok hu room hw (by simpa using hn) left right
  refine ⟨_, h, fun x own ho z => ?_⟩
  have eval (k : X ⊕ Bool) : Sum.elim (Sum.elim x z) id (Sum.map Sum.inl id k) = Sum.elim x id k := by
    cases k <;> rfl
  have hl (i : I) : (left i).read (Sum.elim x z) =
      (label own (A.payload x) i).map (concat A.names) := by
    let head := (A.header i).read x
    have key : (left i).read (Sum.elim x z) = head.map (fun f => Sum.elim f (A.payload x i)) := by
      change (if _ then some _ else none) = Option.map _ (if _ then some _ else none)
      simp only [left, eval]
      split_ifs
      · apply congrArg some
        funext k; cases k <;> exact eval _
      · rfl
    rw [key, show head = _ from ho i]
    cases he : own i <;> simp only [label, he, Option.map_none, Option.map_some]
    rfl
  have hr (i : J × Fin n) : (right i).read (Sum.elim x z) =
      (Exterior.names (data z) i).map (concat A.names) := by
    change (if z (i.1, i.2, none) then some _ else none) =
      Option.map _ (Option.map _ (if z (i.1, i.2, none) then some _ else none))
    split_ifs
    · apply congrArg some
      funext k; cases k <;> rfl
    · rfl
  simp only [hl, hr, match_map]

end Input
end Unification.OmegaNetworks.BatchDescent.Exterior
end

/-! # Checking the contents of each exterior band by short sorts -/

noncomputable section
namespace Unification.OmegaNetworks.BatchDescent.Exterior.Input
open Transcript
open scoped Classical

variable {X I J S Q N K P : Type} [Fintype X] [Fintype J] [Fintype S]
  [Fintype Q] [Fintype K] [Fintype P] (A : Input X I J S Q N K P)
  {F : Type} [Field F] {w h u n : ℕ}

local notation "Z" => Store J n (Body Q K P)
local notation "B" => Body Q K P

def Short (x : X → Bool) (z : Z → Bool) : Prop :=
  ∀ j, Match (fun s => some (concat A.keys (s, x ∘ A.source j s))) (flatten stackRead (data z j))

/-- Each short sort uses only a stack identifier and one stack. It
does not carry a host address or the name of the exterior bit. -/
theorem short_sort [LinearOrder (Option (B → Bool))] (hu : 3 ≤ u)
    (size : Fintype.card S + n * Fintype.card Q ≤ 2 ^ h)
    (small : 2 * 2 ^ h * (Fintype.card K + Fintype.card P + 2) ≤ min u (min (2 ^ ((Nat.clog 2 w) ^ 3)) (2 ^ (w / 2)))) :
    ∃ f : (X ⊕ Z → Bool) → F,
      WideWeight F u (Allowed F w) f
        (8 * Fintype.card (X ⊕ Z) + 10000 * Fintype.card J * 2 ^ h * (Fintype.card K + Fintype.card P + 3)) ∧
      ∀ x z, Canonical z → f (Sum.elim x z) = if A.Short x z then 1 else 0 := by
  let L := Fintype.card (K ⊕ P)
  let T := (S × P) ⊕ (Fin n × B)
  let left (s : S) : RowTap T (K ⊕ P)
    | none => .inr true
    | some (.inl i) => .inr (A.keys s i)
    | some (.inr i) => .inl (.inl (s, i))
  let right (c : Fin n × Q) : RowTap T (K ⊕ P)
    | none => .inl (.inr (c.1, c.2, .inl none))
    | some (.inl i) => .inl (.inr (c.1, c.2, .inl (some i)))
    | some (.inr i) => .inl (.inr (c.1, c.2, .inr i))
  let b := Messages.row L 0
  have hb : wd b = L + 2 := wd_word _
  have hl : L = Fintype.card K + Fintype.card P := Fintype.card_sum
  have ok (o : LinearOrder (Val b)) (hf : Fast F b) : sorter F b h ∈ Allowed F w := by
    refine Or.inr ⟨sort_cheap _ _ hf _ (by omega), ?_⟩
    rw [arity_sorter, hb, hl]
    exact le_min_iff.mp (le_min_iff.mp small).2
  let f (x : T → Bool) : F := if Match (fun i => (left i).read x) (fun c => (right c).read x) then 1 else 0
  let cost := 4 * Fintype.card T + 1000 * 2 ^ h * (1 + (L + 2))
  have key : WideWeight F u (Allowed F w) f cost :=
    match_rows (w := L + 2) ok hu (by simpa using (le_min_iff.mp small).1)
      (by unfold L; omega) (by simpa using size) left right
  let loc (j : J) : T → X ⊕ Z
    | .inl (s, t) => .inl (A.source j s t)
    | .inr (i, k) => .inr (j, i, some k)
  have net := wide_sum (fun _ : J => f) (fun i t => (Sum.inl (loc i t) : (X ⊕ Z) ⊕ Empty))
    (fun _ => cost) hu (fun _ => key)
  let g (x : X ⊕ Z → Bool) := ∏ j, f (x ∘ loc j)
  have hg : WideWeight F u (Allowed F w) g (8 * Fintype.card (X ⊕ Z) + 9 * (Fintype.card J * cost)) := by
    convert net using 1
    · funext x; simp [g, weightedSum, Function.comp_def]
    · simp
  refine ⟨g, ?_, fun x z hp => ?_⟩
  · have hT : Fintype.card T ≤ 2 ^ h * (L + 1) := by
      simp only [T, Body, Fintype.card_sum, Fintype.card_prod, Fintype.card_option, Fintype.card_fin, hl]
      have := Nat.mul_le_mul_right (Fintype.card K + Fintype.card P + 1) size
      nlinarith only [this, Nat.zero_le (Fintype.card S * Fintype.card K), Nat.zero_le (Fintype.card S)]
    have hc : 9 * cost ≤ 10000 * 2 ^ h * (L + 3) := by
      unfold cost
      nlinarith only [hT, Nat.zero_le (2 ^ h), Nat.zero_le (2 ^ h * L)]
    intro a ix
    obtain ⟨v, hv, hn⟩ := hg a ix
    refine ⟨v, hv.trans (Nat.add_le_add_left ?_ _), hn⟩
    rw [← hl]
    nlinarith only [Nat.mul_le_mul_left (Fintype.card J) hc]
  · have hleft j s : (left s).read (Sum.elim x z ∘ loc j) =
        some (concat A.keys (s, x ∘ A.source j s)) := by
      apply congrArg some
      funext i; cases i <;> rfl
    have hright (j : J) (a : Fin n × Q) :
        (right a).read (Sum.elim x z ∘ loc j) = flatten stackRead (data z j) a := by
      let y := line z j a.1
      have he : (right a).read (Sum.elim x z ∘ loc j) = stackRead (y ∘ some) a.2 := by
        change (if y _ then some _ else none) = (if y _ then some _ else none)
        split_ifs
        · apply congrArg some
          funext i; cases i <;> rfl
        · rfl
      have hc : y = encode (data z j a.1) := hp.1 _ _
      rw [he, hc]
      unfold flatten
      cases data z j a.1 <;> rfl
    change (∏ j, f (Sum.elim x z ∘ loc j)) = _
    simp only [f, hleft, hright]
    rw [all_flags]
    unfold Short
    congr! 1

end Unification.OmegaNetworks.BatchDescent.Exterior.Input
end

/-!
# Exterior supply without a prescribed permutation of the blocks

Use one long sort to identify the assigned bands, a dictionary to
make their ordering and padding unique, and one short sort per
exterior name to compare each complete stack.
-/

noncomputable section
namespace Unification.OmegaNetworks.BatchDescent.Exterior.Input
open Transcript Finset
open scoped Classical

variable {X Z F : Type} [Field F] [Fintype X] [Fintype Z] {w u : ℕ}

private theorem combine {a b c : (X ⊕ Z → Bool) → F} {p q r : ℕ} (hu : 3 ≤ u)
    (ha : WideWeight F u (Allowed F w) a p)
    (hb : WideWeight F u (Allowed F w) b q)
    (hc : WideWeight F u (Allowed F w) c r) :
    WideWeight F u (Allowed F w)
      (fun x => ∑ z, a (Sum.elim x z) * b (Sum.elim x z) * c (Sum.elim x z))
      (8 * Fintype.card (X ⊕ Z) + 9 * (p + q + r)) := by
  let f : Fin 3 → (X ⊕ Z → Bool) → F := ![a, b, c]
  let t : Fin 3 → ℕ := ![p, q, r]
  have h : ∀ i, WideWeight F u (Allowed F w) (f i) (t i) := by
    intro i
    fin_cases i
    · exact ha
    · exact hb
    · exact hc
  convert wide_sum f (fun _ => id) t hu h using 1
  · funext x
    simp [weightedSum, Fin.prod_univ_three, f]
  · simp [Fin.sum_univ_three, t]

variable {I J S Q N K P : Type} [Fintype I] [Fintype J] [Fintype S]
  [Fintype Q] [Fintype N] [Fintype K] [Fintype P]
  (A : Input X I J S Q N K P) {h j n : ℕ}

local notation "B" => Body Q K P
local notation "Tape" => Store J n B

/-- On any valid assignment of row names and local stack addresses,
the test compares exactly the required exterior bits. It receives no
inverse permutation or addresses for empty slots. -/
theorem supply (hu : 3 ≤ u) (hj : w ≤ j) (hj' : j + 1 ≤ 2 * w)
    (ha : 2 * 2 ^ (j + 1) * (2 * j + 2) ≤ u)
    (low : w ≤ Fintype.card N + Fintype.card B + 2)
    (high : Fintype.card N + Fintype.card B + 2 ≤ 4 * w)
    (small : 2 * (Fintype.card B + 1) < j)
    (rows : Fintype.card I + Fintype.card J * n ≤ 2 ^ j)
    (size : Fintype.card S + n * Fintype.card Q ≤ 2 ^ h)
    (arity : 2 * 2 ^ h * (Fintype.card K + Fintype.card P + 2) ≤ min u (min (2 ^ ((Nat.clog 2 w) ^ 3)) (2 ^ (w / 2)))) :
    ∃ f : (X → Bool) → F,
      WideWeight F u (Allowed F w) f
        (1000000 * (Fintype.card X + 2 ^ j * (1 + w) + Fintype.card J * 2 ^ h * (Fintype.card K + Fintype.card P + 3))) ∧
      ∀ x owner idx, A.Valid n x owner idx → f x = if A.Supplied x owner idx then 1 else 0 := by
  let order := Fintype.equivFin (Option (B → Bool))
  let : LinearOrder (Option (B → Bool)) := LinearOrder.lift' order order.injective
  have room : 2 * 2 ^ j * (Fintype.card (N ⊕ B) + 2) ≤ u := by
    rw [Fintype.card_sum]
    calc
      _ ≤ 2 * 2 ^ j * (4 * w) := Nat.mul_le_mul_left _ high
      _ ≤ 2 * 2 ^ (j + 1) * (2 * j + 2) := by rw [pow_succ]; nlinarith only [Nat.mul_le_mul_left (2 ^ j) hj, Nat.zero_le (2 ^ j)]
      _ ≤ _ := ha
  obtain ⟨f, hf, ef⟩ := A.long_sort (F := F) hu hj (by omega) room
    (by rwa [Fintype.card_sum]) (by rwa [Fintype.card_sum]) rows
  have ht := check_store (F := F) (Sum.inr : Tape → X ⊕ Tape) hj hj' hu ha small (by omega)
  obtain ⟨g, hg, eg⟩ := A.short_sort (F := F) hu size arity
  let check (x : X → Bool) (z : Tape → Bool) :=
    f (Sum.elim x z) * (if Canonical z then 1 else 0) * g (Sum.elim x z)
  refine ⟨fun x => ∑ z, check x z, ?_, ?_⟩
  · have net := combine hu hf ht hg
    intro a ix
    obtain ⟨v, hv, hn⟩ := net a ix
    refine ⟨v, hv.trans ?_, hn⟩
    have hstore : Fintype.card Tape ≤ 2 ^ j * w := by
      rw [Fintype.card_prod, Fintype.card_prod, Fintype.card_fin, Fintype.card_option, ← mul_assoc]
      exact Nat.mul_le_mul (by omega) (by omega)
    rw [Fintype.card_sum]
    have hh := Nat.mul_le_mul_left (2 ^ j) hj'
    have hshort := Nat.zero_le (Fintype.card J * 2 ^ h * (Fintype.card K + Fintype.card P + 3))
    nlinarith only [hh, hstore, Nat.zero_le (2 ^ j), Nat.zero_le (2 ^ j * w),
      Nat.zero_le (Fintype.card X), hshort]
  · intro x owner idx hvalid
    obtain ⟨z, ⟨hz, hcopy⟩, uniq⟩ := unique_store owner (A.payload x) n hvalid.cap
    change (∑ z, check x z) = _
    rw [sum_eq_single z]
    · unfold check
      rw [ef x owner hvalid.names, ite_eq_left hcopy, ite_eq_left hz, one_mul, one_mul, eg x z hz]
      have hs : A.Short x z ↔ A.Supplied x owner idx :=
        compare owner idx hvalid.cover A.keys (fun j s => x ∘ A.source j s)
          (A.payload x) hvalid.stack (data z) hcopy
      simp only [hs]
    · intro t _ hn
      unfold check
      by_cases hp : Canonical t
      · have hc : ¬Match (label owner (A.payload x)) (Exterior.names (data t)) :=
          fun hh => hn (uniq _ ⟨hp, hh⟩)
        rw [ef x owner hvalid.names, ite_eq_right hc, zero_mul, zero_mul]
      · rw [ite_eq_right hp, mul_zero, zero_mul]
    · simp

end Unification.OmegaNetworks.BatchDescent.Exterior.Input
end

/-!
# Padding exterior stacks to whole rows

Reserve one partial row per occupied holder. Unused slots receive
dummy stacks so the reindexing is a bijection on a fixed tape.
-/

noncomputable section
namespace Unification.OmegaNetworks.BatchDescent.Exterior
open Finset
open scoped Classical

variable {S I : Type} [Fintype S] [DecidableEq I]

/-- A genuine stack and its padding copy occupy distinct slots. -/
structure Grouping (holder : S → I) (C Q : Type) [Fintype Q] where
  order : S ⊕ S ≃ C × Q
  same : ∀ s t, (order (.inl s)).1 = (order (.inl t)).1 → holder s = holder t
  rows : ∀ i, ((univ.filter fun s => holder s = i).image fun s => (order (.inl s)).1).card ≤
    1 + Fintype.card {s // holder s = i} / Fintype.card Q

private theorem padded {B : Type} [Fintype B] (e : S ↪ B)
    (hc : Fintype.card B = 2 * Fintype.card S) :
    ∃ f : S ⊕ S ≃ B, ∀ s, f (.inl s) = e s := by
  let u := Equiv.ofInjective e e.injective
  let v := Equiv.Set.sumCompl (Set.range e)
  have hb := Fintype.card_congr v
  rw [Fintype.card_sum, ← Fintype.card_congr u, hc] at hb
  let w : S ≃ ↥(Set.range e)ᶜ := Fintype.equivOfCardEq (by omega)
  exact ⟨(u.sumCongr w).trans v, fun _ => rfl⟩

abbrev Fiber (holder : S → I) (i : I) := {t // holder t = i}

/-- Ceiling of the stack count divided by the capacity `q`, with
zero rows for an unoccupied holder. -/
def needed (holder : S → I) (q : ℕ) (i : I) :=
  if i ∈ univ.image holder then (Fintype.card (Fiber holder i) - 1) / q + 1 else 0

private theorem needed_le (holder : S → I) (q : ℕ) (i : I) :
    needed holder q i ≤ (if i ∈ univ.image holder then 1 else 0) +
      Fintype.card (Fiber holder i) / q := by
  unfold needed
  have ht := Nat.div_le_div_right (c := q) (Nat.sub_le (Fintype.card (Fiber holder i)) 1)
  split_ifs
  · omega
  · exact Nat.zero_le _

/-- Within each holder the rank fixes both the local row and offset. -/
def orderedSlot (holder : S → I) (q : ℕ) (hq : 0 < q) (i : I)
    (rank : Fiber holder i ≃ Fin (Fintype.card (Fiber holder i))) :
    Fiber holder i ↪ Fin (needed holder q i) × Fin q where
  toFun t := (⟨(rank t).val / q, by
    rw [needed, ite_eq_left (mem_image.mpr ⟨t.val, mem_univ _, t.property⟩)]
    exact Nat.lt_succ_of_le (Nat.div_le_div_right (Nat.le_pred_of_lt (rank t).isLt))⟩,
    ⟨(rank t).val % q, Nat.mod_lt _ hq⟩)
  inj' := by
    intro t t' h
    apply rank.injective
    apply Fin.ext
    simpa only [Nat.div_add_mod] using congrArg (fun z => q * z.1.val + z.2.val) h

private theorem assigned [Fintype I] (holder : S → I) (C Q : Type) [Fintype C] [Fintype Q]
    (q : ℕ) (hQ : Fintype.card Q = q) (hq : 0 < q)
    (hp : (univ.image holder).card * q ≤ Fintype.card S)
    (hsize : Fintype.card C * q = 2 * Fintype.card S)
    (slot : ∀ i, Fiber holder i ↪ Fin (needed holder q i) × Q) :
    ∃ (e : Grouping holder C Q) (r : (Σ i, Fin (needed holder q i)) ↪ C),
      ∀ i (s : Fiber holder i), e.order (.inl s.val) = (r ⟨i, (slot i s).1⟩, (slot i s).2) := by
  let used := univ.image holder
  let n := needed holder q
  have hsum : (∑ i, Fintype.card (Fiber holder i)) = Fintype.card S := by
    rw [← Fintype.card_sigma]
    exact Fintype.card_congr (Equiv.sigmaFiberEquiv holder)
  have total : (∑ i, n i) * q ≤ Fintype.card C * q := calc
    _ ≤ (∑ i, ((if i ∈ used then 1 else 0) + Fintype.card (Fiber holder i) / q)) * q :=
      Nat.mul_le_mul_right _ (sum_le_sum fun i _ => needed_le holder q i)
    _ = used.card * q + ∑ i, Fintype.card (Fiber holder i) / q * q := by
      simp [sum_add_distrib, add_mul, sum_mul]
    _ ≤ used.card * q + Fintype.card S := by
      rw [← hsum]
      exact Nat.add_le_add_left (sum_le_sum fun i _ => Nat.div_mul_le_self _ _) _
    _ ≤ _ := by unfold used; omega
  obtain ⟨rows⟩ : Nonempty ((Σ i, Fin (n i)) ↪ C) :=
    Function.Embedding.nonempty_of_card_le (by
      simpa using Nat.le_of_mul_le_mul_right total hq)
  let e : S ↪ C × Q := (Equiv.sigmaFiberEquiv holder).symm.toEmbedding.trans <|
    ((Function.Embedding.refl I).sigmaMap slot).trans <|
    (Equiv.sigmaProdDistrib _ _).symm.toEmbedding.trans (rows.prodMap (.refl Q))
  obtain ⟨f, hf⟩ := padded e (by simpa [hQ] using hsize)
  have position (i : I) (s : Fiber holder i) :
      f (.inl s.val) = (rows ⟨i, (slot i s).1⟩, (slot i s).2) := by
    rcases s with ⟨s, rfl⟩
    rw [hf]
    rfl
  refine ⟨⟨f, ?_, ?_⟩, rows, position⟩
  · intro s t h
    rw [position _ ⟨s, rfl⟩, position _ ⟨t, rfl⟩] at h
    exact congrArg Sigma.fst (rows.injective h)
  · intro i
    calc
      _ ≤ (univ.image fun j : Fin (n i) => rows ⟨i, j⟩).card := by
        apply card_le_card
        intro c hc
        obtain ⟨s, hs, rfl⟩ := mem_image.mp hc
        rw [position _ ⟨s, (mem_filter.mp hs).2⟩]
        exact mem_image_of_mem _ (mem_univ _)
      _ ≤ n i := by simpa using (card_image_le (s := univ) (f := fun j : Fin (n i) => rows ⟨i, j⟩))
      _ ≤ _ := by
        rw [hQ]
        exact (needed_le holder q i).trans (Nat.add_le_add_right (by split_ifs <;> omega) _)

/-- If one row per occupied holder fits in the padding budget, doubling
the stack count suffices, preserving any prescribed order inside each holder. -/
theorem group_order [Fintype I] (holder : S → I) (C : Type) [Fintype C] (q : ℕ) (hq : 0 < q)
    (hp : (univ.image holder).card * q ≤ Fintype.card S)
    (hsize : Fintype.card C * q = 2 * Fintype.card S)
    (rank : ∀ i, Fiber holder i ≃ Fin (Fintype.card (Fiber holder i))) :
    ∃ (e : Grouping holder C (Fin q)) (r : (Σ i, Fin (needed holder q i)) ↪ C),
      ∀ i (s : Fiber holder i), e.order (.inl s.val) =
        (r ⟨i, (orderedSlot holder q hq i (rank i) s).1⟩, (orderedSlot holder q hq i (rank i) s).2) :=
  assigned holder C (Fin q) q (Fintype.card_fin _) hq hp hsize
    (fun i => orderedSlot holder q hq i (rank i))

theorem group [Fintype I] (holder : S → I) (C Q : Type) [Fintype C] [Fintype Q]
    (hq : 0 < Fintype.card Q) (hp : (univ.image holder).card * Fintype.card Q ≤ Fintype.card S)
    (hsize : Fintype.card C * Fintype.card Q = 2 * Fintype.card S) :
    Nonempty (Grouping holder C Q) := by
  obtain ⟨e, _⟩ := assigned holder C Q _ rfl hq hp hsize fun i =>
    (orderedSlot holder _ hq i (Fintype.equivFin _)).trans <|
      (Function.Embedding.refl _).prodMap (Fintype.equivFin Q).symm.toEmbedding
  exact ⟨e⟩

end Unification.OmegaNetworks.BatchDescent.Exterior
end

/-! # Canonical port ordinals for exterior stacks -/

noncomputable section
namespace Unification.OmegaNetworks.BatchDescent.Exterior
open Finset
open scoped Classical

variable {J S : Type} [Fintype J] [Fintype S] {H m d : ℕ}
  (loc : J → S → Fin H × Fin m) (χ : Fin H → J → Fin d)

private def position (x : J × S) := (loc x.1 x.2, χ (loc x.1 x.2).1 x.1)

def counts : PackRows.Inventory H m d :=
  fun i t c => Fintype.card {x // position loc χ x = ((i, t), c)}

def lengths (b : ℕ) : PackRows.Inventory H m d := fun i t c => counts loc χ i t c * b

theorem lengths_eq (b : ℕ) (i : Fin H) (t : Fin m) (c : Fin d) :
    lengths loc χ b i t c =
      (univ.filter fun x : J × S => loc x.1 x.2 = (i, t) ∧ χ (loc x.1 x.2).1 x.1 = c).card * b := by
  simp only [lengths, counts, Fintype.card_subtype, position, Prod.mk.injEq]

private def flattenFromPoints (l : PackRows.Inventory H m d) :
    (Σ z : (Fin H × Fin m) × Fin d, Fin (l z.1.1 z.1.2 z.2)) ≃ PackRows.Endpoints l where
  toFun p := ⟨p.1.1.1, p.1.1.2, p.1.2, p.2⟩
  invFun p := ⟨((p.1, p.2.1), p.2.2.1), p.2.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

private def sortedIndex {A : Type} [Fintype A] (key : A → ℕ) (hk : Function.Injective key) :
    A ≃ Fin (Fintype.card A) :=
  let e : A ≃ Σ _ : A, Fin 1 :=
    ⟨fun x => ⟨x, 0⟩, Sigma.fst, fun _ => rfl, fun x => by
      rcases x with ⟨x, i⟩; rw [Fin.eq_zero i]⟩
  (e.trans (Routing.pack (fun _ => 1) key (fun _ _ _ _ he => hk he))).trans (finCongr (by simp))

private def index : J × S ≃ Fin (Fintype.card J * Fintype.card S) :=
  ((Fintype.equivFin J).prodCongr (Fintype.equivFin S)).trans finProdFinEquiv

private def orderedAt (z : (Fin H × Fin m) × Fin d) :
    Fiber (position loc χ) z ≃ Fin (Fintype.card (Fiber (position loc χ) z)) :=
  sortedIndex (fun t => (index t.val).val)
    (Fin.val_injective.comp (index.injective.comp Subtype.val_injective))

def stack : J × S ≃ PackRows.Endpoints (counts loc χ) :=
  (Equiv.sigmaFiberEquiv (position loc χ)).symm.trans <|
    (Equiv.sigmaCongrRight (orderedAt loc χ)).trans
      (flattenFromPoints (counts loc χ))

/-- The position of a stack on its channel depends only on the
stack indices present at the same occurrence. -/
theorem stack_slot
    (sep : ∀ i j a b, (loc i a).1 = (loc j b).1 → χ (loc i a).1 i = χ (loc j b).1 j → i = j)
    (i : J) (s : S) :
    (stack loc χ (i, s)).2.2.2.val =
      (univ.filter fun t => loc i t = loc i s ∧ Fintype.equivFin S t < Fintype.equivFin S s).card := by
  let pos := position loc χ
  let key : J × S → ℕ := fun t => (index t).val
  change (∑ _t ∈ (univ.filter fun t : Fiber pos (pos (i, s)) => key t.val < key (i, s)), 1) = _
  rw [sum_filter, ← sum_subtype (univ.filter fun z => pos z = pos (i, s))
    (fun _ => mem_filter_univ _) (fun z => if key z < key (i, s) then 1 else 0), sum_filter,
    Fintype.sum_prod_type, sum_eq_single i]
  · rw [card_eq_sum_ones, sum_filter]
    refine sum_congr rfl fun t _ => ?_
    have he : key (i, t) < key (i, s) ↔ Fintype.equivFin S t < Fintype.equivFin S s := by
      change _ + Fintype.card S * (Fintype.equivFin J i).val <
        _ + Fintype.card S * (Fintype.equivFin J i).val ↔ _
      exact Nat.add_lt_add_iff_right
    by_cases h : loc i t = loc i s <;> simp [pos, position, h, he]
  · intro j _ hj
    refine sum_eq_zero fun t _ => ite_eq_right ?_
    intro he
    exact hj (sep j i t s (congrArg (fun z => z.1.1) he) (congrArg Prod.snd he))
  · simp

private def scale (l : PackRows.Inventory H m d) (b : ℕ) :
    PackRows.Endpoints l × Fin b ≃ PackRows.Endpoints (fun i t c => l i t c * b) where
  toFun p := ⟨p.1.1, p.1.2.1, p.1.2.2.1, finProdFinEquiv (p.1.2.2.2, p.2)⟩
  invFun p := (⟨p.1, p.2.1, p.2.2.1, (finProdFinEquiv.symm p.2.2.2).1⟩,
    (finProdFinEquiv.symm p.2.2.2).2)
  left_inv p := by simp
  right_inv p := by
    obtain ⟨i, t, c, j⟩ := p
    simp only [Prod.mk.eta, Equiv.apply_symm_apply]

/-- All finest bundles of a stack are consecutive at its port. -/
def point (b : ℕ) : (J × S) × Fin b ≃ PackRows.Endpoints (lengths loc χ b) :=
  ((stack loc χ).prodCongr (.refl _)).trans (scale _ b)

@[simp] theorem point_host {b : ℕ} (i : J) (s : S) (k : Fin b) :
    (point loc χ b ((i, s), k)).1 = (loc i s).1 := rfl

@[simp] theorem point_block {b : ℕ} (i : J) (s : S) (k : Fin b) :
    (point loc χ b ((i, s), k)).2.1 = (loc i s).2 := rfl

@[simp] theorem point_channel {b : ℕ} (i : J) (s : S) (k : Fin b) :
    (point loc χ b ((i, s), k)).2.2.1 = χ (loc i s).1 i := rfl

theorem point_slot {b : ℕ} (x : J × S) (k : Fin b) :
    (point loc χ b (x, k)).2.2.2.val = (stack loc χ x).2.2.2.val * b + k.val := by
  change k.val + b * (stack loc χ x).2.2.2.val = _
  ac_rfl

theorem point_rank {b : ℕ} (x : J × S) (k : Fin b) :
    PackRows.rank _ (point loc χ b (x, k)) = PackRows.rank _ (stack loc χ x) * b + k.val := by
  let z := stack loc χ x
  change PackRows.start (fun i => counts loc χ z.1 i z.2.2.1 * b) z.2.1 +
    (finProdFinEquiv (z.2.2.2, k)).val = PackRows.rank _ z * b + k.val
  simp only [PackRows.rank, PackRows.start, PackRows.port, Routing.offset, ← sum_mul,
    show (finProdFinEquiv (z.2.2.2, k)).val = k.val + b * z.2.2.2.val from rfl, Nat.add_mul]
  ac_rfl

private def listPorts (l : PackRows.Inventory H m d) :
    PackRows.Endpoints l ≃ (Σ z : Fin H × Fin d, PackRows.Blocks (PackRows.port (l z.1) z.2)) where
  toFun p := ⟨(p.1, p.2.2.1), p.2.1, p.2.2.2⟩
  invFun p := ⟨p.1.1, p.2.1, p.1.2, p.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- If names sharing a holder always use different channels, the
port ordinals enumerate exactly the stacks of one name at that holder. -/
theorem port_ordinals
    (sep : ∀ i j a b, (loc i a).1 = (loc j b).1 → χ (loc i a).1 i = χ (loc j b).1 j → i = j) (i : J) (v : Fin H) :
    let A := Fiber (fun s => (loc i s).1) v
    ∃ rank : A ≃ Fin (Fintype.card A), ∀ s : A,
      (rank s).val = PackRows.rank _ (stack loc χ (i, s.val)) := by
  intro A
  by_cases hn : Nonempty A
  swap
  · exact ⟨Fintype.equivFin _, fun s => (hn ⟨s⟩).elim⟩
  let n (z : Fin H × Fin d) := ∑ t, counts loc χ z.1 t z.2
  let e : J × S ≃ Σ z, Fin (n z) := ((stack loc χ).trans (listPorts _)).trans
    (Equiv.sigmaCongrRight fun _ => PackRows.order _)
  have key (s : A) : (e (i, s.val)).1 = (v, χ v i) :=
    Prod.ext s.property (congrArg (fun a => χ a i) s.property)
  let pos (s : A) : Fin (n (v, χ v i)) := (e (i, s.val)).2.cast (congrArg n (key s))
  have hi : Function.Injective pos := by
    intro s t h
    have he := (key s).trans (key t).symm
    have eq : e (i, s.val) = e (i, t.val) :=
      Sigma.ext he ((Fin.heq_ext_iff (congrArg n he)).mpr (congrArg Fin.val h))
    exact Subtype.ext (congrArg Prod.snd (e.injective eq))
  have hr : Function.Surjective pos := by
    intro k
    obtain ⟨⟨j, t⟩, he⟩ := e.surjective ⟨(v, χ v i), k⟩
    have hv : (loc j t).1 = v := congrArg (fun a => a.1.1) he
    have hc : χ (loc j t).1 j = χ v i := congrArg (fun a => a.1.2) he
    have := sep j i t hn.some.val (hv.trans hn.some.property.symm)
      (hc.trans (congrArg (fun a => χ a i) hn.some.property.symm))
    subst j
    exact ⟨⟨t, hv⟩, Fin.ext (congrArg (fun z => z.2.val) he)⟩
  let f := Equiv.ofBijective pos ⟨hi, hr⟩
  have hc : n (v, χ v i) = Fintype.card A := by simpa using Fintype.card_congr f.symm
  exact ⟨f.trans (finCongr hc), fun _ => rfl⟩

end Unification.OmegaNetworks.BatchDescent.Exterior
end

/-! # Aligning exterior stacks with the port rows of a contraction -/

noncomputable section
namespace Unification.OmegaNetworks.BatchDescent.Exterior
open Finset PackRows
open scoped Classical

variable {J S C : Type} [Fintype J] [Fintype S] [Fintype C] {H m d b q u v K : ℕ}

private theorem split (n q b : ℕ) (hq : 0 < q) (k : Fin b) :
    (n * b + k.val) / (q * b) = n / q ∧ (n * b + k.val) % (q * b) = n % q * b + k.val := by
  have hb : 0 < b := by have := k.isLt; omega
  have lo : n % q * b + k.val < q * b := calc
    _ < n % q * b + b := Nat.add_lt_add_left k.isLt _
    _ = (n % q + 1) * b := by rw [Nat.add_mul, Nat.one_mul]
    _ ≤ _ := Nat.mul_le_mul_right _ (Nat.mod_lt n hq)
  have he : n * b + k.val = (q * b) * (n / q) + (n % q * b + k.val) := by
    rw [← Nat.add_assoc, Nat.mul_right_comm q b, ← Nat.add_mul, Nat.div_add_mod]
  rw [he, Nat.mul_add_div (Nat.mul_pos hq hb), Nat.div_eq_of_lt lo, Nat.add_zero,
    Nat.mul_add_mod, Nat.mod_eq_of_lt lo]
  exact ⟨rfl, rfl⟩

private theorem aligned (holder : S → Fin H) (ordinal : S → ℕ)
    (rank : ∀ i, Fiber holder i ≃ Fin (Fintype.card (Fiber holder i)))
    (hr : ∀ i s, (rank i s).val = ordinal s.val)
    (hq : 0 < q) (hp : (univ.image holder).card * q ≤ Fintype.card S)
    (hsize : Fintype.card C * q = 2 * Fintype.card S) :
    ∃ e : S ⊕ S ≃ C × Fin q,
      (∀ s, (e (.inl s)).2.val = ordinal s % q) ∧
      (∀ s t, (e (.inl s)).1 = (e (.inl t)).1 ↔
        holder s = holder t ∧ ordinal s / q = ordinal t / q) := by
  obtain ⟨e, r, he⟩ := group_order holder C q hq hp hsize rank
  have pos (s : S) := he (holder s) ⟨s, rfl⟩
  refine ⟨e.order, fun s => ?_, fun s t => ?_⟩
  · rw [pos s]
    change (rank _ _).val % q = _
    rw [hr]
  · constructor
    · intro h
      refine ⟨e.same _ _ h, ?_⟩
      rw [pos s, pos t] at h
      have h' := congrArg (fun z => z.2.val) (r.injective h)
      change (rank _ _).val / q = (rank _ _).val / q at h'
      simpa only [hr] using h'
    · rintro ⟨hh, ho⟩
      rw [he (holder t) ⟨s, hh⟩, pos t]
      apply congrArg (fun j => r ⟨holder t, j⟩)
      apply Fin.ext
      change (rank _ _).val / q = (rank _ _).val / q
      simpa only [hr] using ho

variable (loc : J → S → Fin H × Fin m) (χ : Fin H → J → Fin d) {d' : ℕ}

/-- For the prescribed port order, all active exterior rows pair
one-to-one with their inside rows. The within-row offset is unchanged. -/
theorem pack_ports (sep : ∀ i j a b, (loc i a).1 = (loc j b).1 → χ (loc i a).1 i = χ (loc j b).1 j → i = j)
    (hq : 0 < q) (cap : ∀ i, (univ.image fun s => (loc i s).1).card * q ≤ Fintype.card S)
    (hsize : Fintype.card C * q = 2 * Fintype.card S) (width : q * b = 2 * u)
    (l : Inventory H m d') (L : PackRows.Layout (append l (lengths loc χ b)) u v K) :
    let slot := fun i s k => L.portSlots (extendR l _ (point loc χ b ((i, s), k)))
    ∃ e : J → S ⊕ S ≃ C × Fin q,
      (∀ i s k, (slot i s k).2.val = (e i (.inl s)).2.val * b + k.val) ∧
      (∀ i j s t k a, (slot i s k).1 = (slot j t a).1 ↔
        i = j ∧ (e i (.inl s)).1 = (e j (.inl t)).1) := by
  intro slot
  let ord i s := rank _ (stack loc χ (i, s))
  choose f hf using port_ordinals loc χ sep
  choose e epos erow using fun i => aligned (fun s => (loc i s).1) (ord i)
    (f i) (hf i) hq (cap i) hsize
  refine ⟨e, ?_, ?_⟩
  · intro i s k
    rw [epos]
    unfold slot
    rw [L.ordinal, rank_extendR, point_rank, ← width]
    exact (split (ord i s) q b hq k).2
  · intro i j s t k a
    unfold slot
    rw [L.row_eq, and_assoc, rank_extendR, rank_extendR, point_rank, point_rank, ← width,
      (split _ q b hq k).1, (split _ q b hq a).1]
    change ((loc i s).1 = (loc j t).1 ∧ Fin.natAdd d' (χ (loc i s).1 i) = Fin.natAdd d' (χ (loc j t).1 j) ∧
      ord i s / q = ord j t / q) ↔ _
    constructor
    · rintro ⟨hm, hh, ho⟩
      have := sep i j s t hm ((Fin.natAddEmb d').injective hh)
      subst j
      exact ⟨rfl, (erow i s t).mpr ⟨hm, ho⟩⟩
    · rintro ⟨rfl, hh⟩
      obtain ⟨hm, ho⟩ := (erow i s t).mp hh
      exact ⟨hm, by rw [hm], ho⟩

end Unification.OmegaNetworks.BatchDescent.Exterior
end

section
/-!
# Arity of the short exterior sorts

Stack addresses grow at most quadratically in the beat count. The
payload covers the address, and the logarithm of the entire table
arity fits both caps for a short sorting vertex.
-/

namespace Unification.OmegaNetworks.BatchDescent.Exterior
open Filter

theorem limits (v B : ℕ) :
    ∀ᶠ j : ℕ in atTop, ∀ h p w : ℕ, h ≤ v * j ^ 2 → 2 ^ j ≤ p → p ≤ w → w ≤ 2 ^ (2 * B * j) →
      h + 4 ≤ p ∧ 2 * 2 ^ (h + 2) * (h + 1 + p + 2) ≤ min (2 ^ ((Nat.clog 2 w) ^ 3)) (2 ^ (w / 2)) := by
  let k := v + 4 + 2 * B
  filter_upwards [eventually_ge_atTop (2 * k), replication (by norm_num : (0 : ℝ) < 1) (2 * k)]
    with j hj hr h p w hh hp hw he
  have hj' : 1 ≤ j := by unfold k at hj; omega
  have hq : h + 4 + 2 * B * j ≤ k * j ^ 2 := by
    unfold k
    nlinarith only [hh, Nat.mul_le_mul_left (2 * B) (show j ≤ j ^ 2 by nlinarith),
      show 1 ≤ j ^ 2 by nlinarith]
  have hf : 2 * (k * j ^ 2) ≤ 2 ^ j := by
    have hm := hr (2 ^ j) le_rfl
    rw [Real.rpow_one] at hm
    have hn : (2 : ℕ) ^ (2 * k * j ^ 2) ≤ 2 ^ (2 ^ j) := by exact_mod_cast hm
    simpa [mul_assoc] using (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp hn
  have hl : h + 4 ≤ p := by omega
  have hn : j ≤ Nat.clog 2 w :=
    (Nat.clog_pow 2 j (by decide)).symm.le.trans (Nat.clog_mono_right 2 (hp.trans hw))
  have htop : k * j ^ 2 ≤ (Nat.clog 2 w) ^ 3 := calc
    _ ≤ j * j ^ 2 := Nat.mul_le_mul_right _ (by omega)
    _ = j ^ 3 := by ring
    _ ≤ _ := Nat.pow_le_pow_left hn _
  refine ⟨hl, le_trans ?_ (le_min (Nat.pow_le_pow_right (by decide) (hq.trans htop))
    (Nat.pow_le_pow_right (by decide) (show h + 4 + 2 * B * j ≤ w / 2 by omega)))⟩
  calc
    _ ≤ 2 * 2 ^ (h + 2) * (2 * 2 ^ (2 * B * j)) := Nat.mul_le_mul_left _ (by omega)
    _ = _ := by simp only [pow_add]; ring

/-- Apply both caps to the height and bundle width chosen by the batch recipe. -/
theorem recipe_limits {F : Type} [Field F] (P : Recipe F) (R Q B : ℕ) (hB : 6 + Q ≤ B) :
    ∀ᶠ j : ℕ in atTop, ∀ z w : ℕ, 2 ^ (B * j) ≤ w → w ≤ 2 ^ (2 * B * j) →
      16 * (2 ^ (Q * j) * P.b ^ j) * z ≤ w → w ≤ 32 * (2 ^ (Q * j) * P.b ^ j) * z →
      let h := P.blocks R j
      let p := P.b ^ j * z
      h + 4 ≤ p ∧ 2 * 2 ^ (h + 2) * (h + 1 + p + 2) ≤ min (2 ^ ((Nat.clog 2 w) ^ 3)) (2 ^ (w / 2)) := by
  filter_upwards [eventually_ge_atTop 1, limits (R + P.n * (P.H + 5)) B]
    with j hj ht z w hl hu hlo hup
  apply ht _ _ w _ _ _ hu
  · unfold Recipe.blocks Recipe.group
    nlinarith only [Nat.mul_le_mul_left R (show j ≤ j ^ 2 by nlinarith)]
  · have hd : 32 * 2 ^ (Q * j) * 2 ^ j ≤ 32 * 2 ^ (Q * j) * (P.b ^ j * z) := calc
      _ = 2 ^ (5 + Q * j + j) := by simp [pow_add]
      _ ≤ 2 ^ (B * j) := Nat.pow_le_pow_right (by decide) (by nlinarith)
      _ ≤ w := hl
      _ ≤ _ := by simpa [mul_assoc] using hup
    exact Nat.le_of_mul_le_mul_left hd (by positivity)
  · exact (Nat.le_mul_of_pos_left _ (by positivity : 0 < 16 * 2 ^ (Q * j))).trans
      (by simpa [mul_assoc] using hlo)

end Unification.OmegaNetworks.BatchDescent.Exterior
end

/-! # Exterior row capacity and channels on the reduced host -/

noncomputable section
namespace Unification.OmegaNetworks.BatchDescent
open Finset Packing PackRows
open scoped Classical

namespace Exterior

theorem arity {J S : Type} [Fintype J] [Fintype S] {H m d : ℕ}
    (loc : J → S → Fin H × Fin m) (χ : Fin H → J → Fin d) (b : ℕ) (i : Fin H) (t : Fin m) :
    PackRows.arity (lengths loc χ b i) t =
      (univ.filter fun x : J × S => loc x.1 x.2 = (i, t)).card * b := by
  simp only [PackRows.arity, lengths_eq, ← sum_mul]
  congr 1
  simp only [card_eq_sum_ones, sum_filter]
  rw [sum_comm]
  apply sum_congr rfl
  intro x _
  by_cases h : loc x.1 x.2 = (i, t) <;> simp [h]

end Exterior
namespace Stack.Holders

variable {F : Type} {x y : Wire} {h u a z K H m : ℕ} {G : Diagram F x y}
  {Q : HostNet F (fringe (copies x (2 ^ h * u)) (copies y (2 ^ h * u))) a z}
  (p : Holders G Q K) (f : Q.V ↪ Fin H) (g : Cell a ↪ Fin m)

def loc (i : Outer x y) (t : Cell h) := (f (p.core i t), g (p.block t))

/-- Assign local channels to exactly the exterior names reaching a site. -/
theorem channels (d : ℕ) (hd : 0 < d)
    (names : ∀ v, (univ.filter fun i : Outer x y => ∃ t, p.core i t = v).card ≤ d) :
    ∃ χ : Fin H → Outer x y → Fin d, ∀ i j s t,
      (p.loc f g i s).1 = (p.loc f g j t).1 →
      χ (p.loc f g i s).1 i = χ (p.loc f g j t).1 j → i = j := by
  let A (v : Fin H) := univ.filter fun i => ∃ t, (p.loc f g i t).1 = v
  have lim (v : Fin H) : (A v).card ≤ d := by
    by_cases hv : ∃ z, f z = v
    · obtain ⟨z, rfl⟩ := hv
      simpa [A, loc, f.injective.eq_iff] using names z
    · have no i t : (p.loc f g i t).1 ≠ v := fun he => hv ⟨_, he⟩
      simp [A, no]
  let code (v : Fin H) : ↥(A v) ↪ Fin d :=
    Classical.choice (Function.Embedding.nonempty_of_card_le (by simpa using lim v))
  let χ (v : Fin H) (i : Outer x y) := if hi : i ∈ A v then code v ⟨i, hi⟩ else ⟨0, hd⟩
  refine ⟨χ, fun i j s t eq he => ?_⟩
  have hi : i ∈ A (p.loc f g j t).1 := mem_filter.mpr ⟨mem_univ _, s, eq⟩
  have hj : j ∈ A (p.loc f g j t).1 := mem_filter.mpr ⟨mem_univ _, t, rfl⟩
  rw [eq] at he
  simp only [χ, dite_eq_left hi, dite_eq_left hj] at he
  exact congrArg Subtype.val ((code _).injective he)

/-- Relative to one original name, the tail blocks pay for the final
partial row at every holder. -/
theorem capacity (k q : ℕ) (ha : a ≤ h) (hK : k * q ≤ 2 ^ a)
    (reach : ∀ i, (univ.image (p.core i)).card ≤ k * 2 ^ (h - a)) (i : Outer x y) :
    (univ.image fun t => (p.loc f g i t).1).card * q ≤ Fintype.card (Cell h) := by
  have hc : (univ.image fun t => (p.loc f g i t).1).card ≤ (univ.image (p.core i)).card := by
    change (univ.image (f ∘ p.core i)).card ≤ _
    rw [← image_image]
    exact card_image_le
  calc
    _ ≤ (k * 2 ^ (h - a)) * q := Nat.mul_le_mul_right _ (hc.trans (reach i))
    _ = k * q * 2 ^ (h - a) := by ring
    _ ≤ 2 ^ a * 2 ^ (h - a) := Nat.mul_le_mul_right _ hK
    _ = _ := by rw [← pow_add, Nat.add_sub_of_le ha, card_cell]

/-- The external port inventory counts all exposed bits, in units of
final bundle width. -/
theorem load_eq {d b : ℕ} (χ : Fin H → Outer x y → Fin d) (hu : u = b * z) (v : Q.V) (t : Cell a) :
    (PackRows.arity (Exterior.lengths (p.loc f g) χ b (f v)) (g t) : ℝ) * z =
      (Q.tetherLoad (v, t) : ℝ) := by
  rw [HostNet.tetherLoad, port_load]
  rw [Exterior.arity, Nat.cast_mul, mul_assoc, ← Nat.cast_mul, ← hu, push,
    ← (bit h u x y).sum_comp]
  rw [Fintype.sum_prod_type, sum_comm]
  simp_rw [Fintype.sum_prod_type, Function.comp_apply, p.tip, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [← sum_boole, sum_mul, Fintype.sum_prod_type]
  simp only [loc, Prod.mk.injEq, f.injective.eq_iff, g.injective.eq_iff, mul_comm]

end Stack.Holders
end Unification.OmegaNetworks.BatchDescent
end

/-! # Naming the finest exterior bundles by their source stack -/

noncomputable section
namespace Unification.OmegaNetworks.BatchDescent
open Assembly Packing

variable {F : Type} [Field F] {x y : Wire} {h z c a K : ℕ}

namespace Stack

abbrev strips (h c z : ℕ) (x y : Wire) :
    ((Outer x y × Cell h) × Fin c) × Fin z ≃
    Outer (copies x (2 ^ h * (c * z))) (copies y (2 ^ h * (c * z))) :=
  (Equiv.prodAssoc _ _ _).trans <| ((Equiv.refl _).prodCongr finProdFinEquiv).trans <|
    (Equiv.prodAssoc _ _ _).trans <| (Equiv.prodComm _ _).trans (bit h (c * z) x y)

end Stack

namespace Exterior

variable {S : Scheme F} {r : S.format.obj} {D : Diagram F x y}

theorem boundary_owner (p : S.Presentation r D) (i : Stack.Outer x y) :
    (p.boundary i).val.1.1 = p.vertex (portEnd D i) := by
  have H (j : D.End) : (p.toSeating.ends j).1.1 = p.vertex (D.station j) := by
    obtain ⟨⟨k, t⟩, rfl⟩ := D.portEquiv.surjective j
    rw [p.toSeating.ends_at, D.station_port]
    rfl
  cases i with
  | inl i => exact H (.inl (.inl i))
  | inr i => exact H (.inr (.inl i))

variable {Q : HostNet F (Stack.fringe (copies x (2 ^ h * (c * z))) (copies y (2 ^ h * (c * z)))) a z}
  (p : S.Posting r Q) (L : Stack.Holders D Q K)

abbrev ports := (Stack.strips h c z x y).trans p.toPresentation.boundary

theorem ports_at (i : Stack.Outer x y) (b : Cell h) (j : Fin c) (t : Fin z) :
    (ports p (((i, b), j), t)).val.1.1 = (p.host (L.core i b), p.block (L.block b), 0) := by
  change (p.toPresentation.boundary (Stack.bit _ _ _ _ ((b, finProdFinEquiv (j, t)), i))).val.1.1 = _
  rw [boundary_owner, p.vertex_eq, L.tip]

theorem addresses {d : ℕ} (χ : Fin (2 ^ S.m) → Stack.Outer x y → Fin d)
    (hz : 0 < z) (he : Strips (ports p)) :
    let loc := L.loc p.host p.block
    ∃ e : outer S r z ≃ PackRows.Endpoints (lengths loc χ c),
      (∀ j, (e j).1 = j.val.1 ∧ (e j).2.1 = j.val.2.1) ∧
      ∀ i t, ports p (i, t) =
        toOuter (p.all_uniform (he.uniform hz)) (e.symm (point loc χ c i)) t := by
  intro loc
  obtain ⟨f, hf⟩ := Strips.segments (p.all_uniform (he.uniform hz)) he hz
  let e := f.symm.trans (point loc χ c)
  refine ⟨e, ?_, ?_⟩
  · intro j
    obtain ⟨⟨⟨i, b⟩, u⟩, rfl⟩ := f.surjective j
    rw [show e (f ((i, b), u)) = point loc χ c ((i, b), u) from
      congrArg (point loc χ c) (f.symm_apply_apply _)]
    have hv := ports_at p L i b u ⟨0, hz⟩
    rw [hf] at hv
    exact ⟨(congrArg Prod.fst hv).symm, (congrArg (fun a => a.2.1) hv).symm⟩
  · intro i t
    simp only [e, Equiv.symm_trans_apply, Equiv.symm_symm, Equiv.symm_apply_apply]
    exact hf i t

end Exterior
end Unification.OmegaNetworks.BatchDescent
end

/-! # Exterior descriptors for a canonical port layout -/

noncomputable section
namespace Unification.OmegaNetworks.BatchDescent.Exterior
open Finset
open scoped Classical

/-- The name belongs to the row. Only the stack address is needed for
each active payload inside that row. -/
structure Descriptor (J S I Q : Type) [Fintype I] (n : ℕ) where
  place : J × S ↪ I × Q
  owner : I → Option J
  addr : I → Q → Option S
  owner_eq : ∀ i j, owner i = some j ↔ ∃ s, (place (j, s)).1 = i
  addr_eq : ∀ i q j s, owner i = some j ∧ addr i q = some s ↔ place (j, s) = (i, q)
  bound : ∀ j, count owner j ≤ n

variable {J S I Q : Type} [Fintype I] {n : ℕ}

namespace Descriptor
variable (D : Descriptor J S I Q n)

theorem cover (j : J) (s : S) : ∃! a : I × Q, D.owner a.1 = some j ∧ D.addr a.1 a.2 = some s :=
  ⟨D.place (j, s), (D.addr_eq _ _ _ _).mpr rfl, fun _ h => ((D.addr_eq _ _ _ _).mp h).symm⟩

variable {X N K P : Type} (B : Input X I J S Q N K P) (x : X → Bool)

theorem valid (name : ∀ i, (B.header i).read x = (D.owner i).map B.names)
    (addr : ∀ i j, D.owner i = some j → ∀ q, decode (fun k => B.payload x i (q, .inl k)) =
      (D.addr i q).map B.keys) : B.Valid n x D.owner D.addr := by
  refine ⟨name, ?_, D.cover, D.bound⟩
  intro i j hi q
  have := addr i j hi q
  have h := congrArg (Option.map (fun f : K → Bool => Sum.elim f (fun p => B.payload x i (q, .inr p)))) this
  unfold stackRead
  unfold decode at h
  cases hb : B.payload x i (q, .inl none) <;> simp only [hb, Bool.false_eq_true, ite_false, ite_true,
    Option.map_none, Option.map_some, Option.map_map] at h ⊢ <;> exact h

theorem supplied : B.Supplied x D.owner D.addr ↔ ∀ j s t,
    B.payload x (D.place (j, s)).1 ((D.place (j, s)).2, .inr t) = x (B.source j s t) := by
  constructor
  · intro h j s t
    obtain ⟨hv, hs⟩ := (D.addr_eq _ _ j s).mpr (Prod.mk.eta (p := D.place (j, s))).symm
    exact congrFun (h _ _ _ _ hv hs) t
  · intro h i j k s hv hs
    have he := (D.addr_eq i k j s).mp ⟨hv, hs⟩
    funext t
    simpa only [he, Function.comp_apply] using h j s t

end Descriptor

private theorem descriptor [Fintype S] (loc : J × S ↪ I × Q)
    (same : ∀ a b, (loc a).1 = (loc b).1 → a.1 = b.1)
    (cap : ∀ j, (univ.image fun s => (loc (j, s)).1).card ≤ n) :
    ∃ D : Descriptor J S I Q n, D.place = loc := by
  let owner i := if h : ∃ x, (loc x).1 = i then some h.choose.1 else none
  let addr i q := if h : ∃ x, loc x = (i, q) then some h.choose.2 else none
  have ho i j : owner i = some j ↔ ∃ s, (loc (j, s)).1 = i := by
    unfold owner
    split
    · rename_i h
      refine ⟨fun he => ?_, fun ⟨s, hs⟩ => congrArg some (same _ _ (h.choose_spec.trans hs.symm))⟩
      rw [← Option.some.inj he]
      exact ⟨h.choose.2, h.choose_spec⟩
    · rename_i h
      exact iff_of_false (by simp) (fun ⟨s, hs⟩ => h ⟨(j, s), hs⟩)
  refine ⟨⟨loc, owner, addr, ho, ?_, ?_⟩, rfl⟩
  · intro i q j s
    constructor
    · rintro ⟨ho', ha⟩
      unfold addr at ha
      split at ha
      · rename_i h
        obtain ⟨t, ht⟩ := (ho i j).mp ho'
        have hj := same h.choose (j, t) ((congrArg Prod.fst h.choose_spec).trans ht.symm)
        have eq : h.choose = (j, s) := Prod.ext hj (Option.some.inj ha)
        exact eq ▸ h.choose_spec
      · cases ha
    · intro he
      have h : ∃ x, loc x = (i, q) := ⟨_, he⟩
      exact ⟨(ho i j).mpr ⟨s, congrArg Prod.fst he⟩,
        by simp only [addr, dite_eq_left h, loc.injective (h.choose_spec.trans he.symm)]⟩
  · intro j
    rw [count, sum_boole, Nat.cast_id]
    refine le_trans (card_le_card ?_) (cap j)
    intro i hi
    obtain ⟨s, hs⟩ := (ho i j).mp (mem_filter.mp hi).2
    exact mem_image.mpr ⟨s, mem_univ _, hs⟩

variable [Fintype J] [Fintype S] {H m d b q u v K d' : ℕ}
  (loc : J → S → Fin H × Fin m) (χ : Fin H → J → Fin d)

/-- Construct a descriptor for the rows that actually carry exterior
stacks. The output agreement is stated at every finest bundle. -/
theorem make_descriptor (sep : ∀ i j a b, (loc i a).1 = (loc j b).1 →
      χ (loc i a).1 i = χ (loc j b).1 j → i = j)
    (hb : 0 < b) (hq : 0 < q)
    (cap : ∀ i, (univ.image fun s => (loc i s).1).card * q ≤ Fintype.card S)
    (size : n * q = 2 * Fintype.card S) (width : q * b = 2 * u)
    (l : PackRows.Inventory H m d') (L : PackRows.Layout (PackRows.append l (lengths loc χ b)) u v K) :
    let slot := fun i s k => L.portSlots (PackRows.extendR l _ (point loc χ b ((i, s), k)))
    ∃ D : Descriptor J S (PackRows.Address v K) (Fin q) n,
      ∀ i s k, (slot i s k).1 = (D.place (i, s)).1 ∧
        (slot i s k).2.val = (D.place (i, s)).2.val * b + k.val := by
  intro slot
  obtain ⟨e, he, hr⟩ := pack_ports (C := Fin n) loc χ sep hq cap (by simpa using size) width l L
  let k : Fin b := ⟨0, hb⟩
  let f (z : J × S) := ((slot z.1 z.2 k).1, (e z.1 (.inl z.2)).2)
  have same (x y : J × S) (h : (f x).1 = (f y).1) : x.1 = y.1 := ((hr _ _ _ _ _ _).mp h).1
  have inj : Function.Injective f := by
    rintro ⟨i, s⟩ ⟨j, t⟩ h
    obtain ⟨h, h'⟩ := Prod.mk.inj h
    obtain ⟨rfl, r⟩ := (hr i j s t k k).mp h
    exact Prod.ext rfl (Sum.inl.inj ((e i).injective (Prod.ext r h')))
  let pos := Function.Embedding.mk f inj
  have capacity (i : J) : (univ.image fun s => (pos (i, s)).1).card ≤ n := by
    let A := univ.image fun s => (pos (i, s)).1
    have rep (a : A) : ∃ s, (slot i s k).1 = a.val := by
      obtain ⟨s, _, hs⟩ := mem_image.mp a.property
      exact ⟨s, hs⟩
    choose witness hw using rep
    let g (a : A) := (e i (.inl (witness a))).1
    have hg : Function.Injective g := by
      intro a b hab
      exact Subtype.ext ((hw a).symm.trans (((hr _ _ _ _ k k).mpr ⟨rfl, hab⟩).trans (hw b)))
    simpa only [Fintype.card_coe, Fintype.card_fin] using Fintype.card_le_of_injective g hg
  obtain ⟨D, hD⟩ := descriptor pos same (by convert! capacity using 1; congr! 3)
  refine ⟨D, fun i s z => ?_⟩
  rw [hD]
  exact ⟨(hr i i s s z k).mpr ⟨rfl, rfl⟩, he i s z⟩

end Unification.OmegaNetworks.BatchDescent.Exterior
end
