import Mathlib.Algebra.Group.Indicator
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Data.Set.Finite.Range
import Mathlib.Logic.Relation
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Push

/-! # Unordered phase comparisons, recoverability, and reversible writes

Consolidated from registration-clocks at 8291d60. See docs/REGISTRATION_SPINE.md. -/

/-! What relative phase measurements determine. No dynamics or timestamps. -/
namespace RecordOrder
open Relation
variable {V I : Type*} {G : Type*} [AddCommGroup G]

abbrev Edges (V : Type*) := V → V → Prop

def agrees (E : Edges V) (x y : V → G) :=
  ∀ i j, E i j → x i - x j = y i - y j

/-- Every distinction made by A can also be made by B. -/
def recover (G : Type*) [AddCommGroup G] (A B : Edges V) :=
  ∀ x y : V → G, agrees B x y → agrees A x y

theorem path (E : Edges V) (x y : V → G) (h : agrees E x y)
    {i j : V} (p : EqvGen E i j) : x i - x j = y i - y j := by
  induction p with
  | rel i j e => exact h i j e
  | refl i => simp
  | symm i j _ ih => simpa using congrArg Neg.neg ih
  | trans i j k _ _ a b =>
    calc
      _ = (x i - x j) + (x j - x k) := by abel
      _ = (y i - y j) + (y j - y k) := by rw [a,b]
      _ = _ := by abel

theorem component_shift (E : Edges V) (x y : V → G) :
    agrees E x y ↔ ∀ i j, EqvGen E i j → x i - y i = x j - y j := by
  have swap (a b c d : G) (e : a-b = c-d) : a-c = b-d := by
    calc
      a-c = (a-b)-(c-d)+(b-d) := by abel
      _ = b-d := by rw [e,sub_self,zero_add]
  constructor
  · intro h i j p
    exact swap _ _ _ _ (path E x y h p)
  · intro h i j e
    exact swap _ _ _ _ (h i j (.rel _ _ e))

variable (G) [Nontrivial G]

theorem recover_iff (A B : Edges V) :
    recover G A B ↔ ∀ i j, A i j → EqvGen B i j := by
  classical
  constructor
  · intro h i j a
    by_contra miss
    obtain ⟨g,hg⟩ := exists_ne (0 : G)
    let x : V → G := fun v => if EqvGen B i v then g else 0
    have flat : agrees B x (fun _ => 0) := by
      intro u v e
      have he : EqvGen B u v := .rel _ _ e
      have iffuv : EqvGen B i u ↔ EqvGen B i v :=
        ⟨fun l => .trans _ _ _ l he, fun r => .trans _ _ _ r (.symm _ _ he)⟩
      simp [x, iffuv]
    have bad := h x (fun _ => 0) flat i j a
    simp [x, EqvGen.refl, miss, hg] at bad
  · intro h x y e i j a
    exact path B x y e (h i j a)

theorem redundant (E : Edges V) (i j : V) :
    recover G (fun a b => E a b ∨ (a=i ∧ b=j)) E ↔ EqvGen E i j := by
  rw [recover_iff]
  constructor
  · exact fun h => h i j (Or.inr ⟨rfl,rfl⟩)
  · rintro h a b (e|⟨rfl,rfl⟩)
    · exact .rel _ _ e
    · exact h

def star (e : Option I ↪ V) (S : Set I) : Edges V :=
  fun a b => ∃ i ∈ S, a = e (some i) ∧ b = e none

theorem star_order (e : Option I ↪ V) (A B : Set I) :
    recover G (star e A) (star e B) ↔ A ⊆ B := by
  classical
  constructor
  · intro h i hi
    by_contra miss
    obtain ⟨g,hg⟩ := exists_ne (0 : G)
    let x := fun v => if v = e (some i) then g else 0
    have eq : agrees (star e B) x (fun _ => 0) := by
      rintro _ _ ⟨j,hj,rfl,rfl⟩
      have ne : j ≠ i := by rintro rfl; exact miss hj
      simp [x,ne]
    have bad := h x (fun _ => 0) eq _ _ ⟨i,hi,rfl,rfl⟩
    simp [x,hg] at bad
  · rintro h x y eq _ _ ⟨i,hi,rfl,rfl⟩
    exact eq _ _ ⟨i,h hi,rfl,rfl⟩

/-- Each singleton must exceed its complement in a distinct coordinate. -/
theorem lower_bound [Fintype I] {d : ℕ} (stamp : Set I → Fin d → ℝ)
    (faithful : ∀ A B, (∀ k, stamp A k ≤ stamp B k) ↔ A ⊆ B) :
    Fintype.card I ≤ d := by
  have witness (i : I) : ∃ k, stamp {i}ᶜ k < stamp {i} k := by
    by_contra! h
    exact ((faithful {i} {i}ᶜ).mp h (Set.mem_singleton i)) (Set.mem_singleton i)
  choose f hf using witness
  have inj : Function.Injective f := by
    intro i j eq
    by_contra ne
    have a := (faithful {i} {j}ᶜ).mpr (by simpa using Ne.symm ne) (f i)
    have b := (faithful {j} {i}ᶜ).mpr (by simpa using ne) (f i)
    have c := hf j
    rw [← eq] at c
    exact (not_lt_of_ge b) ((hf i).trans_le a |>.trans c)
  simpa using Fintype.card_le_of_injective f inj

theorem upper_bound (A B : Set I) :
    (∀ i, A.indicator (fun _ => (1:ℝ)) i ≤ B.indicator (fun _ => (1:ℝ)) i) ↔ A ⊆ B := by
  classical
  constructor
  · intro h i hi
    by_contra miss
    exact (not_le_of_gt (zero_lt_one : (0:ℝ) < 1)) (by simpa [hi,miss] using h i)
  · intro h i
    by_cases hi : i ∈ A
    · simp [hi,h hi]
    · by_cases hb : i ∈ B <;> simp [hi,hb]

def finite (E : Edges V) := Set.Finite {p : V × V | E p.1 p.2}

theorem star_finite [Fintype I] (e : Option I ↪ V) (A : Set I) : finite (star e A) := by
  apply (Set.finite_range (fun i : I => (e (some i),e none))).subset
  rintro ⟨a,b⟩ ⟨i,_,rfl,rfl⟩
  exact ⟨i,rfl⟩

theorem unbounded [Infinite V] (d : ℕ) (stamp : Edges V → Fin d → ℝ) :
    ¬ (∀ A B, finite A → finite B → ((∀ k, stamp A k ≤ stamp B k) ↔ recover G A B)) := by
  intro faithful
  let e : Option (Fin (d+1)) ↪ V :=
    (Fintype.equivFin _).toEmbedding.trans (Fin.valEmbedding.trans (Infinite.natEmbedding V))
  have b := lower_bound (fun S => stamp (star e S)) (fun A B =>
    (faithful _ _ (star_finite e A) (star_finite e B)).trans (star_order G e A B))
  simp at b

omit [Nontrivial G]

/-- The configuration is retained. The memory receives a group translation. -/
def write (i j : V) (x : V → G) (m : G) := m + (x i - x j)

variable {G} in
theorem undo (i j : V) (x : V → G) (m : G) :
    write G j i x (write G i j x m) = m := by unfold write; abel

variable {G} in
theorem commute (i j k l : V) (x : V → G) (m : G) :
    write G i j x (write G k l x m) = write G k l x (write G i j x m) := by
  unfold write
  abel

/-- If memory and phase inputs can be chosen independently, reading the final
register alone identifies every possible difference exactly iff at most one
initial offset is admissible. For an actual write require nonempty K. -/
theorem prepared (i j : V) (hne : i ≠ j) (K : Set G) :
    (∀ (x y : V → G) (m n : G), m ∈ K → n ∈ K →
      write G i j x m = write G i j y n → x i - x j = y i - y j) ↔ K.Subsingleton := by
  classical
  constructor
  · intro h m hm n hn
    let x := fun v => if v = i then n else (0 : G)
    let y := fun v => if v = i then m else (0 : G)
    have e : write G i j x m = write G i j y n := by simp [write,x,y,hne.symm,add_comm]
    simpa [x,y,hne.symm] using (h x y m n hm hn e).symm
  · intro hk x y m n hm hn eq
    unfold write at eq
    rw [hk hm hn] at eq
    exact add_left_cancel eq

end RecordOrder

/-! A static comparison. No dynamics, durations, site locations or order on labels. -/
noncomputable section
open Real
namespace RelationOnly

/-- c represents the inner product of the two unit phase vectors.
The floor is a modelling choice, not a time increment. -/
def weight (c : ℝ) := 1 + min 0 c / 2
def pair (a b : ℝ) := weight (cos (b-a))

theorem bounds (a b : ℝ) : 1/2 ≤ pair a b ∧ pair a b ≤ 1 := by
  have h : (-1:ℝ) ≤ min 0 (cos (b-a)) := le_min (by norm_num) (neg_one_le_cos _)
  unfold pair weight
  constructor <;> linarith [min_le_left (0:ℝ) (cos (b-a))]

theorem shift (a b d : ℝ) : pair (a+d) (b+d) = pair a b := by
  simp [pair]

theorem swap (a b : ℝ) : pair b a = pair a b := by
  unfold pair
  rw [show a-b = -(b-a) by ring, cos_neg]

theorem reflect (a b : ℝ) : pair (-a) (-b) = pair a b := by
  unfold pair
  rw [show -b - -a = -(b-a) by ring,cos_neg]

variable {I J : Type*}

def score (a b : I → ℝ) := ⨅ F : Finset I, ∏ i ∈ F, pair (a i) (b i)

theorem nonneg (a b : I → ℝ) : 0 ≤ score a b :=
  le_ciInf fun _ => Finset.prod_nonneg fun i _ =>
    le_trans (by norm_num : (0:ℝ) ≤ 1/2) (bounds (a i) (b i)).1

theorem test (a b : I → ℝ) (F : Finset I) : score a b ≤ ∏ i ∈ F, pair (a i) (b i) := by
  apply ciInf_le
  refine ⟨0,?_⟩
  rintro _ ⟨s,rfl⟩
  exact Finset.prod_nonneg fun i _ => le_trans (by norm_num : (0:ℝ) ≤ 1/2) (bounds (a i) (b i)).1

theorem independent_origins (a b d : I → ℝ) :
    score (fun i => a i + d i) (fun i => b i + d i) = score a b := by
  simp only [score,shift]

theorem restrict_le (a b : I → ℝ) (e : J ↪ I) :
    score a b ≤ score (a ∘ e) (b ∘ e) := by
  refine le_ciInf fun F => ?_
  simpa only [Finset.prod_map,Function.comp_apply] using test a b (F.map e)

theorem relabel (a b : I → ℝ) (e : J ≃ I) :
    score (a ∘ e) (b ∘ e) = score a b := by
  refine le_antisymm ?_ (restrict_le a b e.toEmbedding)
  simpa [Function.comp_def] using restrict_le (a ∘ e) (b ∘ e) e.symm.toEmbedding

theorem finite_floor [Fintype I] (a b : I → ℝ) :
    (1/2:ℝ)^(Fintype.card I) ≤ score a b := by
  refine le_ciInf fun F => ?_
  have h := pow_le_pow_of_le_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)
    (Finset.card_le_univ F)
  refine h.trans ?_
  rw [← Finset.prod_const]
  exact Finset.prod_le_prod₀ (fun _ _ => by norm_num) fun i _ => (bounds (a i) (b i)).1

theorem vanishes (a b : I → ℝ)
    (h : ∀ n : ℕ, ∃ F : Finset I, F.card = n ∧ ∀ i ∈ F, cos (b i-a i) ≤ -1/2) :
    score a b = 0 := by
  refine le_antisymm ?_ (nonneg a b)
  apply ge_of_tendsto' (tendsto_pow_atTop_nhds_zero_of_lt_one
    (by norm_num : (0:ℝ) ≤ 3/4) (by norm_num))
  intro n
  obtain ⟨F,rfl,hF⟩ := h n
  refine (test a b F).trans ?_
  rw [← Finset.prod_const]
  refine Finset.prod_le_prod₀ (fun i _ => le_trans (by norm_num : (0:ℝ) ≤ 1/2)
    (bounds (a i) (b i)).1) ?_
  intro i hi
  unfold pair weight
  linarith [min_le_right (0:ℝ) (cos (b i-a i)),hF i hi]

/-- Traversability in both directions cannot select a strict time direction. -/
theorem reversible_flat (edge : I → I → Prop) (rev : ∀ i j, edge i j → edge j i)
    (t : I → ℝ) (inc : ∀ i j, edge i j → t i ≤ t j) (i j : I) (e : edge i j) :
    t i = t j := le_antisymm (inc i j e) (inc j i (rev i j e))

end RelationOnly
end

/-! Labelled comparison outcomes are retained individually. The single
product score would discard further information. -/
namespace PairKnowledge
open Real RelationOnly

variable {V I G H : Type*}

structure Family (V I : Type*) where
  left : I → V
  right : I → V
  distinct : ∀ i, left i ≠ right i
  unique : ∀ i j, left i = left j → right i = right j → i = j
  forward : ∀ i j, left i = right j → right i ≠ left j

def read (E : Family V I) (f : G → G → H) (x : V → G) (i : I) :=
  f (x (E.left i)) (x (E.right i))

def determines (E : Family V I) (f : G → G → H) (A B : Set I) :=
  ∀ x y, (∀ i ∈ B, read E f x i = read E f y i) → ∀ i ∈ A, read E f x i = read E f y i

/-- Two settings look identical against a background, but differ when compared
with the first setting. All other labels can occupy that background. -/
structure Ambiguous (f : G → G → H) (a b c : G) : Prop where
  same : f a c = f b c
  reverse : f c a = f c b
  visible : f a a ≠ f a b

theorem isolate_values (E : Family V I) (f : G → G → H) {a b c : G}
    (h : Ambiguous f a b c) (i : I) :
    ∃ x y, read E f x i = f a a ∧ read E f y i = f a b ∧ ∀ j, j ≠ i → read E f x j = read E f y j := by
  classical
  let x := fun v => if v = E.right i then a else if v = E.left i then a else c
  let y := fun v => if v = E.right i then b else if v = E.left i then a else c
  refine ⟨x,y,?_,?_,?_⟩
  · simp [read,x,E.distinct i]
  · simp [read,y,E.distinct i]
  intro j ne
  by_cases l : E.left j = E.right i
  · have r : E.right j ≠ E.right i := fun e => E.distinct j (l.trans e.symm)
    simpa [read,x,y,l,r,E.forward j i l] using h.same
  by_cases r : E.right j = E.right i
  · have d : E.left j ≠ E.left i := fun e => ne (E.unique j i e r)
    simpa [read,x,y,l,r,d] using h.reverse
  simp [read,x,y,l,r]

theorem isolate (E : Family V I) (f : G → G → H) {a b c : G}
    (h : Ambiguous f a b c) (i : I) :
    ∃ x y, read E f x i ≠ read E f y i ∧ ∀ j, j ≠ i → read E f x j = read E f y j := by
  obtain ⟨x,y,hx,hy,eq⟩ := isolate_values E f h i
  exact ⟨x,y,by rw [hx,hy]; exact h.visible,eq⟩

theorem exact_order (E : Family V I) (f : G → G → H) {a b c : G}
    (h : Ambiguous f a b c) (A B : Set I) : determines E f A B ↔ A ⊆ B := by
  constructor
  · intro d i hi
    obtain ⟨x,y,ne,eq⟩ := isolate E f h i
    by_contra miss
    exact ne (d x y (fun j hj => eq j (by rintro rfl; exact miss hj)) i hi)
  · exact fun sub _ _ e i hi => e i (sub hi)

theorem antipodes : Ambiguous pair (π/2) (-(π/2)) 0 := by
  constructor
  · simp [pair]
  · simp [pair]
  · unfold pair weight
    rw [show -(π/2)-π/2 = -π by ring]
    norm_num

theorem pair_order (E : Family V I) (A B : Set I) :
    determines E pair A B ↔ A ⊆ B :=
  exact_order E pair antipodes A B

theorem minimum [Fintype I] (E : Family V I) {d : ℕ} (stamp : Set I → Fin d → ℝ)
    (faithful : ∀ A B, (∀ k, stamp A k ≤ stamp B k) ↔ determines E pair A B) :
    Fintype.card I ≤ d :=
  RecordOrder.lower_bound stamp fun A B => (faithful A B).trans (pair_order E A B)

end PairKnowledge

#print axioms RecordOrder.path
#print axioms RecordOrder.component_shift
#print axioms RecordOrder.recover_iff
#print axioms RecordOrder.redundant
#print axioms RecordOrder.star_order
#print axioms RecordOrder.lower_bound
#print axioms RecordOrder.upper_bound
#print axioms RecordOrder.star_finite
#print axioms RecordOrder.unbounded
#print axioms RecordOrder.undo
#print axioms RecordOrder.commute
#print axioms RecordOrder.prepared
#print axioms RelationOnly.bounds
#print axioms RelationOnly.shift
#print axioms RelationOnly.swap
#print axioms RelationOnly.reflect
#print axioms RelationOnly.nonneg
#print axioms RelationOnly.test
#print axioms RelationOnly.independent_origins
#print axioms RelationOnly.restrict_le
#print axioms RelationOnly.relabel
#print axioms RelationOnly.finite_floor
#print axioms RelationOnly.vanishes
#print axioms RelationOnly.reversible_flat
#print axioms PairKnowledge.isolate
#print axioms PairKnowledge.exact_order
#print axioms PairKnowledge.antipodes
#print axioms PairKnowledge.pair_order
#print axioms PairKnowledge.minimum
#print axioms PairKnowledge.isolate_values
