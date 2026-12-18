-- SPDX-License-Identifier: Apache-2.0
-- Adapted to the local tensor and price definitions.
import Unification.OmegaNetworks.PriceGuards

open Unification.OmegaNetworks.Compression.Rounds

/-!
# A short dictionary input at a child occurrence

An interval code and group index specify the occurrence within the
parent. Equality tests on the surrounding addresses are encoded in
the common mask. No global host name enters the dictionary.
-/

noncomputable section
namespace Unification.OmegaNetworks.Compression.Assembly.Window.Tile
open Coloring

abbrev radius (d : ℕ) := (d + 1) * 8
abbrev mask (d n k : ℕ) := Format.vec (radius d + (n + 1)) (.vec k (.vec (radius d + (n + 1)) .bit))
abbrev word (d a n k : ℕ) (A : Format) :=
  Format.pair .bit (.pair .bit (.pair (.addr a)
    (.pair (.addr (n + 1)) (.pair (mask d n k) (.vec (radius d) A)))))

abbrev incoming (m d a n k : ℕ) (A : Format) :=
  Format.pair (.vec (m + (n + 1)) .bit) (.pair .bit
    (.pair (.vec m (mask d n k)) (Fmt.groups m d a (.vec (radius d) A))))

variable {m d a n k : ℕ} {A : Format}

def tile (x : (incoming m d a n k A).obj) (v : B (m + (n + 1))) (b : B a) : (word d a n k A).obj :=
  let p := Match.rowIndex m (n + 1) v
  (x.1 v, x.2.1, b, p.2, x.2.2.1 p.1, (x.2.2.2 p.1).2 b)

def bank (live : B (m + (n + 1)) → Bool) (col : Bool) (nav : (Neighborhood.Rows (m + (n + 1)) k).obj)
    (x : (Fmt.groups m d a A).obj) : (incoming m d a n k A).obj :=
  (live, col, Child.mask (Neighborhood.walks 8 (fun v => (x v).1)) nav, reads 8 x)

theorem width : (word d a n k A).width = 2 + a + (n + 1) +
    2 ^ (radius d + (n + 1)) * (2 ^ k * 2 ^ (radius d + (n + 1))) + 2 ^ (radius d) * A.width := by
  simp only [word, mask, Format.width_pair, Format.width_vec, Format.width_addr]
  rw [Format.width_bit, Format.width_addr (n + 1)]
  ring

def atHost (p : B m × B a) (label : B (n + 1)) : B (m + (n + 1)) :=
  (Match.rowIndex m (n + 1)).symm (p.1, label)

theorem tile_at (x : (incoming m d a n k A).obj) (p : B m × B a) (label : B (n + 1)) :
    tile x (atHost p label) p.2 =
      (x.1 (atHost p label), x.2.1, p.2, label, x.2.2.1 p.1, (x.2.2.2 p.1).2 p.2) := by
  simp only [tile, atHost, Equiv.apply_symm_apply]

end Unification.OmegaNetworks.Compression.Assembly.Window.Tile
end

/-! # One shared dictionary gate per child and group -/

noncomputable section
namespace Unification.OmegaNetworks.Compression.Assembly.Window.Tile
open Coloring
open scoped Classical

variable {F : Type} [Field F] {u m d a n k : ℕ} {A H : Format} {L : Set (Table F)}

theorem project_const {f : A.obj → H.obj}
    (hf : ∀ i, (∃ j, ∀ x, H.code (f x) i = A.code x j) ∨ ∃ b, ∀ x, H.code (f x) i = b) :
    Circuit F A H f (A.width + 34 * H.width) := by
  have h : Install.Depends (H.code ∘ f ∘ A.code.symm) 1 := by
    intro i
    rcases hf i with ⟨j, hj⟩ | ⟨b, hb⟩
    · refine ⟨{j}, by simp, fun x y e => ?_⟩
      simpa only [Function.comp_apply, hj, Equiv.apply_symm_apply] using e j (by simp)
    · exact ⟨∅, by simp, fun x y _ => (hb _).trans (hb _).symm⟩
  exact h.bnet F

abbrev output (m a n : ℕ) (H : Format) := Format.vec (m + (n + 1)) (.vec a H)

private theorem prepare :
    Circuit F (incoming m d a n k A) (output m a n (word d a n k A)) tile
      ((incoming m d a n k A).width + 34 * (output m a n (word d a n k A)).width) := by
  apply project_const
  rintro ⟨v, b, i | i | i | i | i | i⟩
  · exact .inl ⟨.inl (v, i), fun _ => rfl⟩
  · exact .inl ⟨.inr (.inl i), fun _ => rfl⟩
  · exact .inr ⟨(Format.addr a).code b i, fun _ => rfl⟩
  · exact .inr ⟨(Format.addr (n + 1)).code (Match.rowIndex m (n + 1) v).2 i, fun _ => rfl⟩
  · exact .inl ⟨.inr (.inr (.inl ((Match.rowIndex m (n + 1) v).1, i))), fun _ => rfl⟩
  · exact .inl ⟨.inr (.inr (.inr ((Match.rowIndex m (n + 1) v).1, .inr (b, i)))), fun _ => rfl⟩

def cost (m d a n k : ℕ) (A H : Format) :=
  4 * (incoming m d a n k A).width +
    2 ^ (m + (n + 1)) * 2 ^ a * (1 + 137 * (word d a n k A).width + H.width)

def gate (F : Type) [Field F] (g : (word d a n k A).obj → H.obj) :=
  lookup F (word d a n k A) H (fun x y => if g x = y then 1 else 0)

theorem computes (hu : 3 ≤ u) (g : (word d a n k A).obj → H.obj)
    (fit : (word d a n k A).width + H.width ≤ u) (allowed : gate F g ∈ L) :
    Map F u L (incoming m d a n k A) (output m a n H)
      (fun x v b => g (tile x v b)) (cost m d a n k A H) := by
  have one : Map F u L (word d a n k A) H g (1 + (word d a n k A).width + H.width) :=
    Kernel.lookup fit allowed
  have run := Map.vec _ (fun _ : B (m + (n + 1)) => Map.vec _ (fun _ : B a => one))
  refine ((Map.circuit hu prepare).comp run).mono ?_
  simp only [cost, output, Format.width_vec]
  exact le_of_eq (by ring)

end Unification.OmegaNetworks.Compression.Assembly.Window.Tile
end

/-!
# Printing child records from their parent bank

The walk table and the mask of address coincidences are computed once
per host. Eight grouped reads share the long addresses across all groups.
-/

noncomputable section
namespace Unification.OmegaNetworks.Compression.Assembly.Window.Tile

open Coloring

abbrev raw (m d a n k : ℕ) (A : Format) :=
  Format.pair (.vec (m + (n + 1)) .bit) (.pair .bit
    (.pair (Neighborhood.Rows (m + (n + 1)) k) (Fmt.groups m d a A)))

def bankCost (m d a n k : ℕ) (A : Format) (v N t : ℕ) :=
  24 * (raw m d a n k A).width +
    4 * (2 ^ m * (100 + (m + 2 ^ radius d)) ^ 20 + 2 ^ (m + (n + 1)) * (100 + t) ^ 40) + 9 * readCost m d v N

variable {F : Type} [Field F] {u m d a n k v N t : ℕ} {L : Set (Table F)} {A H : Format}

def fill (x : (raw m d a n k A).obj) : (incoming m d a n k A).obj :=
  bank x.1 x.2.1 x.2.2.1 x.2.2.2

variable {I : Type*} (hu : 3 ≤ u) (ht : Access F u L (m + d) v N)
    (cap : 2 ^ a * (Walks 8 d A).width ≤ v)
    (hm : m + (n + 1) ≤ t) (hq : 2 ^ (radius d + (n + 1)) ≤ t) (hk : 2 ^ k ≤ t)
    (X : I → (raw m d a n k A).obj)
    (recip : ∀ i, Fmt.Reciprocal (.vec a A) (X i).2.2.2)

include hu ht cap hm hq hk recip

theorem bank_net :
    Computes F u L (raw m d a n k A) (incoming m d a n k A) X (fill ∘ X) (fun _ => 1)
      (bankCost m d a n k A v N t) := by
  let R := raw m d a n k A
  let T := Format.vec (m + (n + 1)) .bit
  let W := Neighborhood.Rows m d
  let C := Neighborhood.Rows (m + (n + 1)) k
  let G := Fmt.groups m d a A
  let M := Format.pair T (.pair .bit (.pair (.pair W C) G))
  let nav (x : R.obj) : W.obj := fun i => (x.2.2.2 i).1
  let prepare (x : R.obj) : M.obj := (x.1, x.2.1, (nav x, x.2.2.1), x.2.2.2)
  have pre : Circuit F R M prepare (R.width + 2 * M.width) := by
    let idx : M.pins → R.pins
      | .inl i => .inl i
      | .inr (.inl i) => .inr (.inl i)
      | .inr (.inr (.inl (.inl (i, j)))) => .inr (.inr (.inr (i, .inl j)))
      | .inr (.inr (.inl (.inr i))) => .inr (.inr (.inl i))
      | .inr (.inr (.inr i)) => .inr (.inr (.inr i))
    exact Circuit.project idx (by rintro x (i | i | (⟨i, j⟩ | i) | i) <;> rfl)
  obtain ⟨s, hs, h₁⟩ := Neighborhood.cheap_walks F m d 8 (by decide)
  obtain ⟨p, hp, h₂⟩ := Child.cheap_mask F hm hq hk
  have run := (hs.par (Circuit.id F C)).comp hp
  have moves := reads_net hu ht (fun i => (X i).2.2.2) recip cap
  have mask := Computes.of_map (x := fun i => (nav (X i), (X i).2.2.1))
    (Map.circuit (L := L) hu run) (fun _ => rfl)
  have live := Computes.of_map (x := fun i => (X i).1)
    (Map.circuit (L := L) hu (Circuit.id F T)) (fun _ => rfl)
  have col := Computes.of_map (x := fun i => (X i).2.1)
    (Map.circuit (L := L) hu (Circuit.id F .bit)) (fun _ => rfl)
  have post := live.par (col.par (mask.par moves))
  have done := (Computes.of_map (x := X) (Map.circuit hu pre) (fun _ => rfl)).comp post
  simp only [one_mul] at done
  refine done.mono ?_
  have hr : R.width = T.width + Format.bit.width + C.width + G.width := by
    simp only [R, raw, T, C, G, Format.width_pair]
    omega
  have hd : M.width = R.width + W.width := by
    simp only [M, Format.width_pair, hr]
    omega
  have hv : W.width ≤ G.width := by
    unfold W G Neighborhood.Rows Fmt.groups Fmt.bank
    simp only [Format.width_vec, Format.width_pair]
    exact Nat.mul_le_mul_left _ (Nat.le_add_right _ _)
  change _ ≤ 24 * R.width + 4 * (2 ^ m * (100 + (m + 2 ^ ((d + 1) * 8))) ^ 20 +
    2 ^ (m + (n + 1)) * (100 + t) ^ 40) + 9 * readCost m d v N
  omega

theorem print_net (g : (word d a n k A).obj → H.obj)
    (fit : (word d a n k A).width + H.width ≤ u) (ok : gate F g ∈ L) :
    Computes F u L (raw m d a n k A) (output m a n H) X
      (fun i w j => g (tile (fill (X i)) w j)) (fun _ => 1)
      (bankCost m d a n k A v N t + cost m d a n k A H) := by
  have b := bank_net hu ht cap hm hq hk X recip
  have p := Computes.of_map (x := fill ∘ X) (y := fun i w j => g (tile (fill (X i)) w j))
    (computes hu g fit ok) (fun _ => rfl)
  simpa only [mul_one] using b.comp p

end Unification.OmegaNetworks.Compression.Assembly.Window.Tile
end

/-! # Comparing local windows from gathered records and child masks -/

noncomputable section
namespace Unification.OmegaNetworks.Compression.Assembly.Window

open Coloring

variable {V W X : Type} {A : Format} {d h e ℓ a m m' k t r : ℕ}

/-- The group coordinate stays fixed along each walk. The record
decoders are common to all host names and both environments. -/
structure View (α : Env V X d h e ℓ) (loc : V ↪ B m × B a) (T : (Fmt.groups m d a A).obj)
    (D : A.obj → (Match.Input d h e e ℓ).obj) (R : A.obj → B h → B e → Option (B d))
    (Z : A.obj → X) : Prop where
  nav : ∀ v j, loc (α.nav v j) = ((T (loc v).1).1 j, (loc v).2)
  data : ∀ v, α.data v = D ((T (loc v).1).2 (loc v).2)
  recv : ∀ v, α.recv v = R ((T (loc v).1).2 (loc v).2)
  extra : ∀ v, α.extra v = Z ((T (loc v).1).2 (loc v).2)

variable {α : Env V X d h e ℓ} {β : Env W X d h e ℓ} {loc : V ↪ B m × B a} {loc' : W ↪ B m' × B a}
  {T : (Fmt.groups m d a A).obj} {T' : (Fmt.groups m' d a A).obj}
  {D : A.obj → (Match.Input d h e e ℓ).obj} {R : A.obj → B h → B e → Option (B d)} {Z : A.obj → X}
  (H : View α loc T D R Z) (H' : View β loc' T' D R Z)

include H in
theorem View.node (p : List (B d)) :
    loc (α.node p) = (visit (fun v => (T v).1) (loc α.root).1 p, (loc α.root).2) := by
  induction p with
  | nil => rfl
  | cons j p ih => rw [show α.node (j :: p) = α.nav (α.node p) j from rfl, H.nav, ih]; rfl

variable {b : (Neighborhood.Rows (m + t) k).obj} {b' : (Neighborhood.Rows (m' + t) k).obj}
  (hmask : Child.mask (Neighborhood.walks r (fun v => (T v).1)) b (loc α.root).1 =
    Child.mask (Neighborhood.walks r (fun v => (T' v).1)) b' (loc' β.root).1)

include H H' hmask

theorem View.index_agree {v v' : V} {w w' : W} (hv : Related α β r v w)
    (hv' : Related α β r v' w') (i j : B t) :
    Child.index b ((Match.rowIndex m t).symm ((loc v).1, i)) ((Match.rowIndex m t).symm ((loc v').1, j)) =
      Child.index b' ((Match.rowIndex m' t).symm ((loc' w).1, i))
        ((Match.rowIndex m' t).symm ((loc' w').1, j)) := by
  obtain ⟨p, hp, rfl, rfl⟩ := hv
  obtain ⟨q, hq, rfl, rfl⟩ := hv'
  simp only [H.node, H'.node]
  exact Child.index_agree hmask hp hq i j

theorem View.agree (hself : ∀ i, b i 0 = i) (hself' : ∀ i, b' i 0 = i)
    (hr : (reads r T (loc α.root).1).2 (loc α.root).2 =
      (reads r T' (loc' β.root).1).2 (loc' β.root).2) : Agree α β r := by
  have recs (p : List (B d)) (hp : p.length ≤ r) :
      (T (loc (α.node p)).1).2 (loc (α.node p)).2 =
      (T' (loc' (β.node p)).1).2 (loc' (β.node p)).2 := by
    obtain ⟨i, hi⟩ := Child.visit_slot p hp
    simpa only [reads, hi, H.node, H'.node] using congrFun hr i
  refine ⟨fun p q hp hq => ?_, fun p hp => ?_, fun p hp => ?_, fun p hp => ?_⟩
  · rw [← loc.injective.eq_iff, ← loc'.injective.eq_iff]
    simp only [H.node, H'.node, Prod.mk.injEq, and_true]
    exact Child.visit_agree hmask hp hq hself hself'
  · rw [H.data, H'.data, recs p hp]
  · rw [H.recv, H'.recv, recs p hp]
  · rw [H.extra, H'.extra, recs p hp]

end Unification.OmegaNetworks.Compression.Assembly.Window
end

/-!
# The window input for a grouped contraction

The host record keeps the original pattern codes, the local selectors
and one matching input. The latter contains the neighboring interval
labels, with no long host name in a block record.
-/

noncomputable section
namespace Unification.OmegaNetworks.Compression.Assembly.Window
open Coloring Packing

variable {F : Type} (S : Scheme F) (a n b : ℕ)

abbrev Tags := Format.vec S.m (.vec a (.vec n (.addr (n + 1))))
abbrev Fields := Format.pair S.format
  (.pair (Tags S a n) (.pair (.vec n .bit) (Branches.format S.m a (n + S.e) b)))

abbrev Source := Format.pair (.vec n (.addr S.ℓ)) (.pair (.vec (n + S.e) (.addr b))
  (Match.Input S.d n S.e S.e (n + 1)))

def gather (order : B a → B n → B S.h) (x : (Fields S a n b).obj) :
    (Fmt.groups S.m S.d a (Source S n b)).obj :=
  fun v =>
    let nav := (x.1 v).1
    (nav, fun i =>
      let atom j := (x.1 v).2 (order i j)
      (atom, fun j => x.2.2.2 ((v, i), j), x.2.2.1,
       fun j => (x.2.1 v i j, (S.decode (atom j)).outgoing),
       fun j w => x.2.1 (nav w) i j))

variable {n b}

def matching (x : (Source S n b).obj) := x.2.2

def receiving (x : (Source S n b).obj) (j : B n) (i : B S.e) :=
  ((S.decode (x.1 j)).peer 0 i).map Prod.fst

def detail [Field F] (P : Gadget F) (x : (Source S n b).obj) :
    Scheme.Posting.Detail S (ChoiceTag P) n :=
  (x.1, fun j => Branches.read P (x.2.1 j))

end Unification.OmegaNetworks.Compression.Assembly.Window
end

/-!
# Forming the grouped window records

Use one exchange for all neighboring labels. Pattern decoding is local
to one old occurrence. The other operations only copy or permute bits.
-/

noncomputable section
namespace Unification.OmegaNetworks.Compression.Assembly.Window
open Coloring
open scoped Classical

variable {F : Type} (S : Scheme F) (a n b : ℕ)

abbrev Outgoing := Format.vec S.e (.pair .bit (.pair (.addr S.d) (.addr S.e)))
abbrev LabelSet := Format.vec a (.vec n (.addr (n + 1)))
private abbrev ByBlock (A : Format) := Format.vec S.m (.vec a (.vec n A))
private abbrev Remote := Format.vec S.m (.vec S.d (LabelSet a n))

def labelBank (x : (Fields S a n b).obj) : (Fmt.bank S.m S.d (LabelSet a n)).obj :=
  fun i => ((x.1 i).1, x.2.1 i)

def collectCost (v N p : ℕ) :=
  gatherCost S.m S.d v N + 100 * ((Fields S a n b).width + (Fmt.groups S.m S.d a (Source S n b)).width)
    + 2 ^ S.m * 2 ^ a * 2 ^ n * p

variable [Field F] {u v N p : ℕ} {L : Set (Table F)} {I : Type*}

def outgoingGate : Table F :=
  letI : DecidableEq (Outgoing S).obj := Classical.typeDecidableEq _
  lookup F (.addr S.ℓ) (Outgoing S) (fun i y => if (S.decode i).outgoing = y then 1 else 0)

theorem map_outgoing (fit : S.ℓ + (Outgoing S).width ≤ u) (ok : outgoingGate S ∈ L) :
    Map F u L (.addr S.ℓ) (Outgoing S) (fun i => (S.decode i).outgoing)
      (1 + S.ℓ + (Outgoing S).width) := by
  have hw : (Format.addr S.ℓ).width + (Outgoing S).width ≤ u := by rwa [Format.width_addr]
  have hg := Kernel.lookup hw ok
  rw [Format.width_addr] at hg
  exact hg

/-- The arbitrary function in the hypothesis is evaluated on one old
pattern code, independently of the number of hosts and blocks. -/
theorem computes_gather (hu : 3 ≤ u) (ht : Access F u L (S.m + S.d) v N)
    (cap : (LabelSet a n).width ≤ v)
    (out : Map F u L (.addr S.ℓ) (Outgoing S) (fun i => (S.decode i).outgoing) p)
    (order : B a → B n → B S.h) (X : I → (Fields S a n b).obj)
    (recip : ∀ i, Fmt.Reciprocal (LabelSet a n) (labelBank S a n b (X i))) :
    Computes F u L (Fields S a n b) (Fmt.groups S.m S.d a (Source S n b))
      X (gather S a n b order ∘ X) (fun _ => 1) (collectCost S a n b v N p) := by
  let A := Fields S a n b
  let H := Fmt.bank S.m S.d (LabelSet a n)
  let C := ByBlock S a n (.addr S.ℓ)
  let O := ByBlock S a n (Outgoing S)
  let R := Remote S a n
  let D := Fmt.groups S.m S.d a (Source S n b)
  have label : Circuit F A H (labelBank S a n b) (A.width + 2 * H.width) := by
    let pins : H.pins → A.pins
      | (i, .inl t) => .inl (i, .inl t)
      | (i, .inr t) => .inr (.inl (i, t))
    apply Circuit.project pins
    rintro x ⟨i, t|t⟩ <;> rfl
  let pattern (x : A.obj) : C.obj := fun i j k => (x.1 i).2 (order j k)
  have locate : Circuit F A C pattern (A.width + 2 * C.width) :=
    Circuit.project (fun z => .inl (z.1, .inr (order z.2.1 z.2.2.1, z.2.2.2))) (fun _ _ => rfl)
  have expand : Map F u L C O (fun x i j k => (S.decode (x i j k)).outgoing)
      (2 ^ S.m * (2 ^ a * (2 ^ n * p))) :=
    Map.vec _ fun _ => Map.vec _ fun _ => Map.vec _ fun _ => out
  let Y := labelBank S a n b ∘ X
  have relay := (Computes.of_map (x := X) (y := Y) (Map.circuit (L := L) hu label) (fun _ => rfl)).comp
    (gather_neighbors (LabelSet a n) hu ht cap Y recip)
  have keep := Computes.of_map (x := X) (y := X) (Map.circuit (L := L) hu (Circuit.id F A)) (fun _ => rfl)
  have localMap := (Map.circuit hu locate).comp expand
  have middle := keep.pair hu ((Computes.of_map (x := X) localMap (fun _ => rfl)).pair hu relay)
  let W := Format.pair A (.pair O R)
  let join (x : W.obj) : D.obj := fun i =>
    ((x.1.1 i).1, fun j =>
      (pattern x.1 i j, fun t => x.1.2.2.2 ((i, j), t), x.1.2.2.1,
       fun k => (x.1.2.1 i j k, x.2.1 i j k), fun k w => x.2.2 i w j k))
  have post : Circuit F W D join (W.width + 2 * D.width) := by
    let pins : D.pins → W.pins
      | (i, .inl s) => .inl (.inl (i, .inl s))
      | (i, .inr (j, .inl (k, s))) => .inl (.inl (i, .inr (order j k, s)))
      | (i, .inr (j, .inr (.inl (t, s)))) => .inl (.inr (.inr (.inr ⟨((i, j), t), s⟩)))
      | (_, .inr (_, .inr (.inr (.inl s)))) => .inl (.inr (.inr (.inl s)))
      | (i, .inr (j, .inr (.inr (.inr (.inl (k, .inl s)))))) => .inl (.inr (.inl (i, j, k, s)))
      | (i, .inr (j, .inr (.inr (.inr (.inl (k, .inr s)))))) => .inr (.inl (i, j, k, s))
      | (i, .inr (j, .inr (.inr (.inr (.inr (k, w, s)))))) => .inr (.inr (i, w, j, k, s))
    apply Circuit.project pins
    rintro x ⟨i, s | ⟨j, ⟨k, s⟩ | ⟨t, s⟩ | s | ⟨k, s | s⟩ | ⟨k, w, s⟩⟩⟩ <;> rfl
  have H' := middle.comp (Computes.of_map (Map.circuit hu post) (y := gather S a n b order ∘ X)
    (fun _ => rfl))
  simp only [one_mul] at H'
  refine H'.mono ?_
  have hsize : H.width + C.width + O.width + R.width ≤ D.width := by
    simp only [H, C, O, R, D, Remote, LabelSet, ByBlock, Fmt.groups, Fmt.bank, Source,
      Match.Input, Fmt.occ, Outgoing, Format.width_vec, Format.width_pair]
    ring_nf
    omega
  change _ ≤ gatherCost _ _ _ _ + 100 * (A.width + D.width) + _
  rw [show W.width = A.width + (O.width + R.width) by simp only [W, Format.width_pair]]
  simp only [mul_assoc, A]
  omega

end Unification.OmegaNetworks.Compression.Assembly.Window
end

/-!
# Reading a state from its window tape

The block permutation and the letter decoders are common to all terms.
The state supplies the chosen grouping, color and selectors.
-/

noncomputable section
namespace Unification.OmegaNetworks.Compression.Assembly.State
open Coloring Packing Window
open scoped Classical

variable {F : Type} [Field F] {S : Scheme F} {P : Gadget F} {a h z Δ D k b : ℕ} {B' : ℝ}
  (u : State S P a h z Δ D k B')
  (order : B a → B (h - a) → B S.h) (x : (Fields S a (h - a) b).obj)

structure Supplied : Prop where
  old : x.1 = u.r
  closed : ∀ v j, (u.r (u.p.host v)).1 j ∈ Set.range u.p.host
  index : ∀ v i, order (cellIndex a v) i = u.p.block ((splitCell a u.ha).symm (v, (cellIndex _).symm i))
  label : ∀ v i j, x.2.1 (u.p.host v) (cellIndex a i) j =
    Scheme.Posting.label a u.g (v, i) ((cellIndex _).symm j)
  color : ∀ i, x.2.2.1 i = decide (thick u.m.color ((cellIndex _).symm i))
  choice : ∀ v i, Branches.read P (x.2.2.2 (u.p.placeGroup a v, i)) = u.selector (v, i)

variable {u order x} (hs : u.Supplied order x)
include hs

theorem Supplied.navigate (v : u.G.V) (j : B S.d) :
    u.p.host (u.p.nav v j) = (u.r (u.p.host v)).1 j := by
  have h : ∃ w, u.p.host w = (u.r (u.p.host v)).1 j := hs.closed v j
  rw [Scheme.Posting.nav, dite_eq_left h]
  exact h.choose_spec

theorem Supplied.view :
    Window.View u.env (u.p.placeGroup a) (Window.gather S a (h - a) b order x)
      (Window.matching S) (Window.receiving S) (Window.detail S P) := by
  let tape := Window.gather S a (h - a) b order x
  have layer v i j : ((tape (u.p.host v)).2 (cellIndex a i)).1 j =
      (u.r (u.p.host v)).2 (u.p.block ((splitCell a u.ha).symm (i, (cellIndex _).symm j))) := by
    change (x.1 (u.p.host v)).2 (order (cellIndex a i) j) = _
    rw [hs.old, hs.index]
  constructor
  · rintro ⟨v, i⟩ j
    change (u.p.host (u.p.nav v j), cellIndex a i) = ((x.1 (u.p.host v)).1 j, cellIndex a i)
    rw [hs.old, hs.navigate]
  · rintro ⟨v, i⟩
    change u.p.records a u.ha u.g u.m.color (v, i) =
      (x.2.2.1, fun j => (x.2.1 (u.p.host v) (cellIndex a i) j,
        (S.decode (((tape (u.p.host v)).2 (cellIndex a i)).1 j)).outgoing),
      fun j w => x.2.1 ((x.1 (u.p.host v)).1 w) (cellIndex a i) j)
    simp only [layer, hs.old, ← hs.navigate, hs.label, show x.2.2.1 = _ from funext hs.color]
    rfl
  · rintro ⟨v, i⟩
    funext j t
    change _ = ((S.decode (((tape (u.p.host v)).2 (cellIndex a i)).1 j)).peer 0 t).map Prod.fst
    rw [layer]
    rfl
  · rintro ⟨v, i⟩
    exact Prod.ext (funext fun j => (layer v i j).symm) (funext fun j => (hs.choice (v, i) j).symm)

end Unification.OmegaNetworks.Compression.Assembly.State
end

/-! # The short inputs that determine a local contraction record -/

noncomputable section
namespace Unification.OmegaNetworks.Compression.Assembly.State
open Coloring Packing Window
open scoped Classical

variable {F : Type} [Field F] {S : Scheme F} {P : Gadget F} {a h z Δ D k b : ℕ} {B' : ℝ}
  (u : State S P a h z Δ D k B')

/-- A parent-group record may include additional counters along with
the source packet. The last field allows the long host names to be
compared using short masks. -/
structure Board (d : ℕ) (A : Format) (read : A.obj → (Source S (h - a) b).obj) where
  parent : (Fmt.groups S.m S.d a A).obj
  child : (Neighborhood.Rows (S.m + ((h - a) + 1)) d).obj
  live : B (S.m + ((h - a) + 1)) → Bool
  self : ∀ i, child i 0 = i
  view : Window.View u.env (u.p.placeGroup a) parent
    (matching S ∘ read) (receiving S ∘ read) (detail S P ∘ read)

variable {u} {v : State S P a h z Δ D k B'} {d : ℕ} {A : Format}
  {read : A.obj → (Source S (h - a) b).obj}

namespace Board
variable (p : u.Board d A read)

abbrev tape := Tile.bank p.live u.col p.child p.parent

def childAt (t : Site (u.G.V × Cell a) (h - a)) :=
  Child.host u.p.host (h - a) (t.1.1, t.2)

def look := Tile.tile p.tape (childAt u.v) (cellIndex a u.v.1.2)

private theorem look_eq :
    p.look = (p.live (childAt u.v), u.col, cellIndex a u.v.1.2, intervalCode _ u.v.2,
      Child.mask (Neighborhood.walks 8 (fun w => (p.parent w).1)) p.child (u.p.host u.v.1.1),
      (reads 8 p.parent (u.p.host u.v.1.1)).2 (cellIndex a u.v.1.2)) :=
  Tile.tile_at p.tape (u.p.placeGroup a u.v.1) (intervalCode _ u.v.2)

variable {p} {q : v.Board d A read}

theorem agrees (he : p.look = q.look) : u.Same v 8 ∧ u.v.1.2 = v.v.1.2 := by
  rw [look_eq, look_eq] at he
  simp only [Prod.mk.injEq] at he
  obtain ⟨_, hc, hg, hl, hm, hr⟩ := he
  exact ⟨⟨p.view.agree q.view hm p.self q.self hr, hc, hl⟩, (cellIndex a).injective hg⟩

theorem index_eq (he : p.look = q.look)
    (x : Site (u.G.V × Cell a) (h - a)) (y : Site (v.G.V × Cell a) (h - a))
    (hr : Related u.env v.env 4 x.1 y.1) (hk : intervalCode _ x.2 = intervalCode _ y.2) :
    Child.index p.child (childAt u.v) (childAt x) = Child.index q.child (childAt v.v) (childAt y) := by
  rw [look_eq, look_eq] at he
  simp only [Prod.mk.injEq] at he
  obtain ⟨_, _, _, hl, hm, _⟩ := he
  have hi := p.view.index_agree q.view hm (related_root.widen (by decide)) (hr.widen (by decide))
    (intervalCode _ u.v.2) (intervalCode _ x.2)
  exact hi.trans (congrArg₂ (fun i j => Child.index q.child (Tile.atHost (v.p.placeGroup a v.v.1) i)
    (Tile.atHost (v.p.placeGroup a y.1) j)) hl hk)

end Board
end Unification.OmegaNetworks.Compression.Assembly.State
end

/-! # Canonical host, block, and span addresses for a contraction -/

noncomputable section
namespace Unification.OmegaNetworks.Compression.Assembly.State.Board
open Coloring Packing History Window
open scoped Classical

variable {F : Type} [Field F] {S : Scheme F} {P : Gadget F} {a h z Δ D k b : ℕ} {B' : ℝ}
  {u : State S P a h z Δ D k B'} {d : ℕ} {A : Format}
  {read : A.obj → (Source S (h - a) b).obj}
  (p : u.Board d A read)

def recenter (v : Site (u.G.V × Cell a) (h - a)) : (u.recenter v).Board d A read :=
  ⟨p.parent, p.child, p.live, p.self, ⟨p.view.nav, p.view.data, p.view.recv, p.view.extra⟩⟩

def Live : Prop := ∀ i, p.live i = true ↔ i ∈ Set.range (Child.host u.p.host (h - a))

variable {hz : 0 < z} {e : ℕ} (M : Book S P z hz) (room : u.Room e) (cap : ℕ) (le : Δ ≤ D)

abbrev assign : u.Assignment le (M.scheme (S.m + ((h - a) + 1)) d a e cap) :=
  let address := Child.host u.p.host (h - a)
  ⟨address, (cellIndex a).toEmbedding, fun v w => Child.index p.child (address v) (address w),
    fun v => (room.recenter v).visible⟩

theorem look_at (v : Site (u.G.V × Cell a) (h - a)) :
    Tile.tile p.tape ((p.assign M room cap le).vertex v).1 ((p.assign M room cap le).vertex v).2.1 =
      (p.recenter v).look := rfl

theorem live_at (live : p.Live) (i : B (S.m + ((h - a) + 1))) (j : B a) :
    p.live i = true ↔ (i, j, 0) ∈ Set.range (p.assign M room cap le).vertex := by
  rw [live]
  constructor
  · rintro ⟨⟨v, w⟩, rfl⟩
    obtain ⟨b, rfl⟩ := (cellIndex a).surjective j
    exact ⟨((v, b), w), rfl⟩
  · rintro ⟨v, hv⟩
    exact ⟨(v.1.1, v.2), congrArg Prod.fst hv⟩

end Unification.OmegaNetworks.Compression.Assembly.State.Board
end

/-!
# Transport of charges to a contracted occurrence

Agreement on the local records identifies the contributors to an
occurrence, counting each host once even if several walks reach it.
-/

noncomputable section
namespace Unification.OmegaNetworks.Compression.Assembly.State
open Coloring Packing Window Finset
open scoped Classical

variable {F : Type} [Field F] {S : Scheme F} {P : Gadget F} {a h z Δ D k b : ℕ} {B' : ℝ}
    {u v : State S P a h z Δ D k B'}

theorem Same.route_iff (e : u.Same v 8) {i : u.H.V} {j : v.H.V}
    (hr : Related u.env v.env 2 i j) (t : Cell (h - a)) :
    u.g.route u.m u.col i t = u.v ↔ v.g.route v.m v.col j t = v.v := by
  let w := e.agree.restrict (by decide : 4 ≤ 8)
  have center : Names u.env v.env (u.c.site u.v) (v.c.site v.v) :=
    ⟨related_root.widen (by decide), e.key⟩
  have move : Names u.env v.env
      (u.c.site (u.g.route u.m u.col i t)) (v.c.site (v.g.route v.m v.col j t)) := by
    have hm := w.motion hr u.col (cellIndex _ t)
    have hv := v.c.moved v.col j t
    rw [← e.layout] at hv
    rw [← e.layout]
    exact (u.c.moved u.col i t) ▸ hv ▸ hm
  simpa only [u.c.site.injective.eq_iff, v.c.site.injective.eq_iff] using w.identical move center

namespace Board
variable {d : ℕ} {A : Format} {read : A.obj → (Source S (h - a) b).obj}
    {p : u.Board d A read} {q : v.Board d A read}

/-- Agreement preserves the complete parent record, including any counters
in addition to the fields consumed by the history decoder. -/
theorem source_eq (he : p.look = q.look) {i : u.H.V} {j : v.H.V}
    (hr : Related u.env v.env 2 i j) :
    (p.parent (u.p.placeGroup a i).1).2 (u.p.placeGroup a i).2 =
      (q.parent (v.p.placeGroup a j).1).2 (v.p.placeGroup a j).2 := by
  obtain ⟨path, hp, rfl, rfl⟩ := hr
  have ha := Tile.tile_at p.tape (u.p.placeGroup a u.v.1) (intervalCode _ u.v.2)
  have hb := Tile.tile_at q.tape (v.p.placeGroup a v.v.1) (intervalCode _ v.v.2)
  have hrec := congrArg (fun z => z.2.2.2.2.2) (ha.symm.trans (he.trans hb))
  change (reads 8 p.parent (u.p.placeGroup a u.env.root).1).2 (u.p.placeGroup a u.env.root).2 =
    (reads 8 q.parent (v.p.placeGroup a v.env.root).1).2 (v.p.placeGroup a v.env.root).2 at hrec
  obtain ⟨t, ht⟩ := Child.visit_slot path (hp.trans (by decide : 2 ≤ 8))
  simpa only [reads, ht, p.view.node, q.view.node] using congrFun hrec t

private def inbound (u : State S P a h z Δ D k B') :=
  univ.filter fun t : u.H.V × Cell (h - a) => u.g.route u.m u.col t.1 t.2 = u.v

private theorem inbound_eq (u : State S P a h z Δ D k B') (l : u.H.V × Cell (h - a) → ℝ) :
    push (Function.uncurry (u.g.route u.m u.col)) l u.v = ∑ i ∈ inbound u, l i := by
  unfold Packing.push inbound
  rw [sum_filter]
  apply sum_congr rfl
  rintro ⟨i, b⟩ _
  by_cases he : u.g.route u.m u.col i b = u.v <;> simp [he]

private theorem counterpart (e : u.Same v 8) (i : u.H.V × Cell (h - a)) (hi : i ∈ inbound u) :
    ∃ j ∈ inbound v, Related u.env v.env 2 i.1 j.1 ∧ i.2 = j.2 := by
  have hloc := (mem_filter.mp hi).2
  have place : (u.g.route u.m u.col i.1 i.2).1 = u.v.1 := congrArg Prod.fst hloc
  have win : i.1 ∈ u.env.issuers :=
    (congrArg (fun x => i.1 ∈ u.q.neighborhood x) place).mp (u.q.window_move u.g u.m u.col i.1 i.2)
  obtain ⟨j, _, hj⟩ := Related.issuers (β := v.env) win
  exact ⟨(j, i.2), mem_filter.mpr ⟨mem_univ _, (e.route_iff hj _).mp hloc⟩, hj, rfl⟩

/-- Pushforward adds the charges on the entire fiber of the receiving site. -/
theorem push_eq (he : p.look = q.look) (l : u.H.V × Cell (h - a) → ℝ) (r : v.H.V × Cell (h - a) → ℝ)
    (agree : ∀ i j, Related u.env v.env 2 i j → ∀ t, l (i, t) = r (j, t)) :
    push (Function.uncurry (u.g.route u.m u.col)) l u.v =
      push (Function.uncurry (v.g.route v.m v.col)) r v.v := by
  have e := (agrees he).1
  have same {i i' : u.H.V} {j j' : v.H.V}
      (hi : Related u.env v.env 2 i j) (hj : Related u.env v.env 2 i' j') :
      i = i' ↔ j = j' := (e.agree.restrict (by decide : 2 ≤ 8)).equal hi hj
  choose f hf hrel hblk using counterpart e
  rw [inbound_eq, inbound_eq]
  apply sum_bij f hf
  · intro i hi j hj eq
    exact Prod.ext ((same (hrel _ hi) (hrel _ hj)).mpr (congrArg Prod.fst eq))
      ((hblk _ hi).trans ((congrArg Prod.snd eq).trans (hblk _ hj).symm))
  · intro j hj
    obtain ⟨i, hi, ⟨path, hs, hj', hi'⟩, hb⟩ := counterpart e.symm j hj
    have h : Related u.env v.env 2 i.1 j.1 := ⟨path, hs, hi', hj'⟩
    exact ⟨i, hi, Prod.ext ((same (hrel _ hi) h).mp rfl) ((hblk _ hi).symm.trans hb.symm)⟩
  · intro i hi
    exact (agree _ _ (hrel i hi) i.2).trans (congrArg (fun b => r ((f i hi).1, b)) (hblk i hi))

end Board
end Unification.OmegaNetworks.Compression.Assembly.State
end

/-! # One local lookup table for every reachable contraction branch -/

noncomputable section
namespace Unification.OmegaNetworks.Compression.Assembly.State.Board
open Coloring Packing History Window
open scoped Classical

variable {F : Type} [Field F] {S : Scheme F} {P : Gadget F} {a h z Δ D k b : ℕ} {B' : ℝ}
  {d : ℕ} {A : Format} {read : A.obj → (Source S (h - a) b).obj}
  {hz : 0 < z} {e : ℕ} (M : Book S P z hz) (cap : ℕ) (le : Δ ≤ D)
  {I : Type*} (U : I → State S P a h z Δ D k B')
  (board : ∀ i, (U i).Board d A read) (room : ∀ i, (U i).Room e)
  {Y : Type} (blank : Y)
  (post : I → B (S.m + ((h - a) + 1)) → B a → (Post.record d e M.d (.addr cap)).obj → Y)

theorem print_table (live : ∀ i, (board i).Live)
    (agree : ∀ i j t u, ((board i).recenter t).look = ((board j).recenter u).look →
      ∀ v, post i (childAt t) (cellIndex a t.1.2) v = post j (childAt u) (cellIndex a u.1.2) v)
    (vacant : ∀ i x y, (board i).live x = false → post i x y Post.vacant = blank) :
    ∃ f : (Tile.word S.d a (h - a) d A).obj → Y, ∀ i x y,
      f (Tile.tile (board i).tape x y) =
        post i x y ((U i).records M (room i) cap ((board i).assign M (room i) cap le) x y) := by
  let g i := (board i).assign M (room i) cap le
  have ranked (i : I) : (U i).Ranked (g i) :=
    fun v j => visible_index ((room i).recenter v) j
  let J := Σ i : I, Site ((U i).G.V × Cell a) (h - a)
  let key (x : J) := ((board x.1).recenter x.2).look
  let value (x : J) := post x.1 (childAt x.2) (cellIndex a x.2.1.2)
    (((U x.1).recenter x.2).localRecord M ((room x.1).recenter x.2) cap (g x.1))
  have eqn : Function.FactorsThrough value key := by
    rintro ⟨i, t⟩ ⟨j, u⟩ he
    change ((board i).recenter t).look = ((board j).recenter u).look at he
    have H := (agrees he).1.localRecord (le_refl 8) M ((room i).recenter t) ((room j).recenter u)
      cap (g i) (g j) (index_eq he) (ranked i) (ranked j)
    exact (congrArg _ H).trans (agree i j t u he _)
  let f := Function.extend key value (fun _ => blank)
  refine ⟨f, fun i x y => ?_⟩
  have ht := (board i).live_at M (room i) cap le (live i) x y
  by_cases hl : (board i).live x = true
  · obtain ⟨t, he⟩ := ht.mp hl
    have h₁ : ((g i).vertex t).1 = x := congrArg Prod.fst he
    have h₂ : ((g i).vertex t).2.1 = y := congrArg (fun z => z.2.1) he
    rw [← h₁, ← h₂]
    exact (eqn.extend_apply (fun _ => blank) ⟨i, t⟩).trans
      (congrArg _ ((U i).record_at M (room i) cap (g i) t).symm)
  · have he : Tile.tile (board i).tape x y ∉ Set.range key := by
      rintro ⟨⟨j, t⟩, hq⟩
      have hq' : (board j).live (childAt t) = (board i).live x := congrArg Prod.fst hq
      exact hl (hq' ▸ (live j _).mpr ⟨(t.1.1, t.2), rfl⟩)
    have hv : (U i).records M (room i) cap (g i) x y = Post.vacant :=
      (g i).record_vacant _ _ (x, y, 0) (mt ht.mpr hl)
    exact (Function.extend_apply' _ _ _ he).trans
      ((congrArg _ hv).trans (vacant i x y (Bool.eq_false_iff.mpr hl))).symm

end Unification.OmegaNetworks.Compression.Assembly.State.Board
end

/-! # Cost of producing every child record with one additional table label -/

noncomputable section
namespace Unification.OmegaNetworks.Compression.Assembly.State.Board
open Coloring Packing History Window
open scoped Classical

variable {F : Type} [Field F] {S : Scheme F} {P : Gadget F} {a h z Δ D k b : ℕ} {B' : ℝ}
  {u : State S P a h z Δ D k B'} {d : ℕ} {A : Format}
  {read : A.obj → (Source S (h - a) b).obj}

def raw (p : u.Board d A read) : (Tile.raw S.m S.d a (h - a) d A).obj :=
  (p.live, u.col, p.child, p.parent)

variable {hz : 0 < z} {e : ℕ} (M : Book S P z hz) (cap : ℕ) (le : Δ ≤ D)
    {I : Type*} (U : I → State S P a h z Δ D k B')
    (board : ∀ i, (U i).Board d A read) (room : ∀ i, (U i).Room e)
    (Y : Format) (blank : Y.obj)
    (post : I → B (S.m + ((h - a) + 1)) → B a → (Post.record d e M.d (.addr cap)).obj → Y.obj)

/-- The table is fixed for the entire family, before choosing the
routing bound or admissible dictionary. -/
theorem print_net (live : ∀ i, (board i).Live)
    (agree : ∀ i j t u, ((board i).recenter t).look = ((board j).recenter u).look →
      ∀ v, post i (childAt t) (cellIndex a t.1.2) v = post j (childAt u) (cellIndex a u.1.2) v)
    (vacant : ∀ i x y, (board i).live x = false → post i x y Post.vacant = blank)
    (recip : ∀ i, Fmt.Reciprocal (.vec a A) (board i).parent) :
    ∃ table : Table F, wd table.1 + wd table.2.1 = (Tile.word S.d a (h - a) d A).width + Y.width ∧
      ∀ {u v N t : ℕ} {L : Set (Table F)},
      3 ≤ u → table ∈ L → (Tile.word S.d a (h - a) d A).width + Y.width ≤ u →
      Access F u L (S.m + S.d) v N → 2 ^ a * (Walks 8 S.d A).width ≤ v →
      S.m + ((h - a) + 1) ≤ t → 2 ^ (Tile.radius S.d + ((h - a) + 1)) ≤ t → 2 ^ d ≤ t →
      Computes F u L (Tile.raw S.m S.d a (h - a) d A) (Tile.output S.m a (h - a) Y)
        (fun i => (board i).raw)
        (fun i x y => post i x y ((U i).records M (room i) cap ((board i).assign M (room i) cap le) x y))
        (fun _ => 1) (Tile.bankCost S.m S.d a (h - a) d A v N t + Tile.cost S.m S.d a (h - a) d A Y) := by
  obtain ⟨f, hf⟩ := print_table M cap le U board room blank post live agree vacant
  refine ⟨Tile.gate F (H := Y) f, by simp only [Tile.gate, lookup, wd_word], ?_⟩
  intro u v N t L hu allowed fit access send hm hq hd
  have H := Tile.print_net hu access send hm hq hd (fun i => (board i).raw) recip f fit allowed
  have eqn : (fun i x y => f (Tile.tile (Tile.fill (board i).raw) x y)) =
      fun i x y => post i x y ((U i).records M (room i) cap ((board i).assign M (room i) cap le) x y) :=
    funext fun i => funext fun x => funext fun y => hf i x y
  rwa [eqn] at H

end Unification.OmegaNetworks.Compression.Assembly.State.Board
end

/-! # Pulling a scalar factor through the attached border -/

noncomputable section
namespace Unification.OmegaNetworks.Compression.Packing.Border

variable {F T : Type} [Field F] [Fintype T] {a b x y : Wire}
  (Z : Border F T x y a b) {G : Diagram F a b}
  {S : Assembly.Scheme F} {r : S.format.obj}

theorem attach_factor (q : S.Presentation r G) (v : Val x) (w : Val y) :
    (Z.attach G).eval v w = Assembly.Fmt.weight S.scalar r * (Z.attach G.sweep).eval v w := by
  rw [Z.eval_attach, Z.eval_attach]
  simp only [q.sweep_eval, Finset.mul_sum, mul_assoc]

end Unification.OmegaNetworks.Compression.Packing.Border
end

/-!
# Addresses of the frozen stations after a change of host

The parent host is shared by all blocks of a child. Within a block,
a short pair of indices suffices to recover the old table and pins.
Unused candidates and the core station require no frozen record.
-/

noncomputable section
namespace Unification.OmegaNetworks.Compression.Assembly.Attachment
open Packing Coloring
open scoped Classical

variable {F T : Type} {D : Template F} (A : Attachment D) (Y : Template F) (k : ℕ)

abbrev Place (Y : Template F) (k : ℕ) := B Y.scheme.m × B Y.scheme.h × B k

abbrev pointer := Format.pair .bit (.pair (.addr D.scheme.h) (.addr A.k))

def tag : Option (B D.scheme.h × B A.k) → A.pointer.obj
  | none => (false, 0, 0)
  | some t => (true, t)

def untag (x : A.pointer.obj) := if x.1 then some x.2 else none

theorem untag_tag (x : Option (B D.scheme.h × B A.k)) : A.untag (A.tag x) = x := by
  cases x <;> rfl

structure Relocation where
  parent : B Y.scheme.m → B D.scheme.m
  prev : B Y.scheme.m → B Y.scheme.h → B k → Option (B D.scheme.h × B A.k)

namespace Relocation
variable {A Y k} (R : A.Relocation Y k)

def flags : (Format.vec Y.scheme.m (.vec Y.scheme.h (.vec k A.pointer))).obj :=
  fun i j l => A.tag (R.prev i j l)

def back (j : Place Y k) : Option A.scheme.Vtx :=
  (R.prev j.1 j.2.1 j.2.2).map (Prod.mk (R.parent j.1))

def kept (r : A.format.obj) (j : Place Y k) :=
  (R.back j).filter (fun u => A.live (r.2 u.1 u.2.1) u.2.2 && decide (u.2.2 ≠ 0))

variable [Field F] [Fintype T] {x y a b : Wire} {u v : ℕ} {L : Fringe x y T}
  {G : HostNet F L D.scheme.h u} {H : HostNet F L Y.scheme.h v} {Z : Border F T a b x y}
  {r : A.format.obj} {s : Y.format.obj}
  (q : A.Encloses r G Z) (p : Y.Encodes s H) (slot : T → B k)

structure Moves : Prop where
  positive : ∀ t, slot t ≠ 0
  iff : ∀ j t, R.back j = some (q.pres.vertex (.inr t)) ↔
    j = (p.post.host (H.park t).1, p.post.block (H.park t).2, slot t)

theorem active (j : Place Y k) (w : A.scheme.Vtx) (h : R.kept r j = some w) :
    ∃ t, w = q.pres.vertex (.inr t) := by
  simp only [kept, Option.filter_eq_some_iff, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨t|t, ht⟩ := (q.occupied w).mp h.2.1
  · exact (h.2.2 (by rw [← ht, q.internal])).elim
  · exact ⟨t, ht.symm⟩

theorem kept_iff (h : R.Moves q p slot) (j : Place Y k) (t : T) :
    R.kept r j = some (q.pres.vertex (.inr t)) ↔
      j = (p.post.host (H.park t).1, p.post.block (H.park t).2, slot t) := by
  have he := (q.occupied _).mpr ⟨.inr t, rfl⟩
  have hn : (q.pres.vertex (.inr t)).2.2 ≠ 0 := by rw [q.frozen]; exact q.positive t
  simp only [kept, Option.filter_eq_some_iff, Bool.and_eq_true, decide_eq_true_eq, he, true_and, h.iff]
  exact and_iff_left hn

end Relocation
end Unification.OmegaNetworks.Compression.Assembly.Attachment
end

/-! # Bounding the number of live frozen stations at one occurrence -/

noncomputable section
namespace Unification.OmegaNetworks.Compression.Assembly.Attachment

open Coloring Packing Finset
open scoped Classical

def occupiedSeats {k : ℕ} (live : B k → Bool) : Finset (B k) :=
  univ.filter fun j => j ≠ 0 ∧ live j = true

variable {F T : Type} [Field F] [Fintype T] {x y a b : Wire} {D : Template F}
  {A : Attachment D} {r : A.format.obj} {u N : ℕ} {L : Fringe x y T}
  {G : HostNet F L D.scheme.h u} {Z : Border F T a b x y} {δ : ℝ}

/-- Every occupied seat apart from the core pays at least one charge
of size `δ`, and all its charges occur at the same parked location. -/
theorem Encloses.slot_count (q : A.Encloses r G Z) (hd : 0 < δ)
    (charge : ∀ t, δ ≤ L.scale * L.charge t)
    (bound : ∀ v i, G.load v i ≤ (N : ℝ) * δ) (v : B D.scheme.m) (i : B D.scheme.h) :
    (occupiedSeats (A.live (r.2 v i))).card ≤ N := by
  let seats := occupiedSeats (A.live (r.2 v i))
  have image (j) (hj : j ∈ seats) :
      ∃ t, q.core.post.host (G.park t).1 = v ∧ q.core.post.block (G.park t).2 = i ∧ q.slot t = j := by
    obtain ⟨hn, hl⟩ := (mem_filter.mp hj).2
    obtain ⟨t | t, ht⟩ := (q.occupied (v, i, j)).mp hl
    · rw [q.internal] at ht
      exact (hn (congrArg (fun p => p.2.2) ht).symm).elim
    · rw [q.frozen] at ht
      exact ⟨t, (Prod.mk.inj ht).1, Prod.mk.inj (Prod.mk.inj ht).2⟩
  change seats.card ≤ N
  by_cases he : seats.Nonempty
  swap
  · simp [not_nonempty_iff_eq_empty.mp he]
  obtain ⟨j, hj⟩ := he
  obtain ⟨t, ht, ht', _⟩ := image j hj
  let p := G.park t
  let s := univ.filter fun y => G.park y = p
  have hsub : seats ⊆ s.image q.slot := by
    intro k hk
    obtain ⟨y, hy, hy', hslot⟩ := image k hk
    have hp : G.park y = p := Prod.ext (q.core.post.host.injective (hy.trans ht.symm))
      (q.core.post.block.injective (hy'.trans ht'.symm))
    exact mem_image.mpr ⟨y, mem_filter.mpr ⟨mem_univ _, hp⟩, hslot⟩
  refine ((card_le_card hsub).trans card_image_le).trans ?_
  have hcost : (s.card : ℝ) * δ ≤ (N : ℝ) * δ := calc
    _ = ∑ _ ∈ s, δ := by simp
    _ ≤ ∑ y ∈ s, L.scale * L.charge y := sum_le_sum fun y _ => charge y
    _ = L.scale * push G.park L.charge p := by
      rw [← mul_sum, push]
      simp only [s, sum_filter]
      congr 1
      apply sum_congr rfl
      intro i _
      split <;> rfl
    _ ≤ G.load p.1 p.2 := by
      unfold HostNet.load
      have := G.rate_nonneg
      exact (le_add_of_nonneg_left (by positivity)).trans (le_add_of_nonneg_right (by positivity))
    _ ≤ _ := bound _ _
  exact_mod_cast le_of_mul_le_mul_right hcost hd

end Unification.OmegaNetworks.Compression.Assembly.Attachment
end

/-! # Relabeling attachment records without changing any port order -/

noncomputable section
namespace Unification.OmegaNetworks.Compression.Assembly.Attachment

open Coloring Packing

variable {F T : Type} {D : Template F} (A : Attachment D) (n : ℕ) (read : B n → B A.ℓ)

/-- Only the label code changes. All local station and span indices are preserved. -/
abbrev recode : Attachment D where
  k := A.k
  e := A.e
  ℓ := n
  decode := A.decode ∘ read
  live := A.live ∘ read
  charge := A.charge ∘ read
  coreSpan := A.coreSpan

variable [Field F] [Fintype T] {x y a b : Wire} {u : ℕ} {L : Fringe x y T}
  {G : HostNet F L D.scheme.h u} {Z : Border F T a b x y} {A n read}
  {core : D.format.obj} {old : A.label.obj} {fresh : (A.recode n read).label.obj}

def Encloses.recode (q : A.Encloses (core, old) G Z) (h : old = fun i j => read (fresh i j)) :
    (A.recode n read).Encloses (core, fresh) G Z := by
  subst old
  exact {
    full := q.full
    tether := q.tether
    core := q.core
    pres := {
      vertex := q.pres.vertex
      pin := q.pres.pin
      cover := q.pres.cover
      sample := q.pres.sample
      vacant := q.pres.vacant
      proper := q.pres.proper
      internal := q.pres.internal
      input := q.pres.input
      output := q.pres.output }
    directed := q.directed
    occupied := q.occupied
    slot := q.slot
    positive := q.positive
    internal := q.internal
    frozen := q.frozen
    charge := q.charge
    ordered := q.ordered }

variable (q : A.Encloses (core, old) G Z) (h : old = fun i j => read (fresh i j))

@[simp] theorem Encloses.recode_core : (q.recode h).core = q.core := by subst old; rfl
@[simp] theorem Encloses.recode_slot : (q.recode h).slot = q.slot := by subst old; rfl
@[simp] theorem Encloses.recode_vertex : (q.recode h).pres.vertex = q.pres.vertex := by subst old; rfl

variable {width height : ℕ}

omit [Field F] in
include h in
theorem recode_fits (fit : A.scheme.Fits (A.rows (core, old)) width height) :
    (A.recode n read).scheme.Fits ((A.recode n read).rows (core, fresh)) width height := by
  subst old
  exact fit

theorem Encloses.recode_store (fit : A.scheme.Fits (A.rows (core, old)) width height)
    (i : Val a) (j : Val b) :
    (A.recode n read).scheme.store _ (recode_fits h fit) ((q.recode h).pres.exterior i j) =
      A.scheme.store _ fit (q.pres.exterior i j) := by
  subst old
  rfl

end Unification.OmegaNetworks.Compression.Assembly.Attachment
end

/-! # Enlarging a station's span index without changing its bits or value -/

noncomputable section
namespace Unification.OmegaNetworks.Compression.Assembly.Attachment
open Coloring
open scoped Classical

structure Station (F : Type) (e : ℕ) where
  width : B e → ℕ
  value : ((Σ j, Fin (width j)) → Bool) → F

namespace Station
variable {F : Type} {d k e f : ℕ}

def ofPattern (p : Pattern F d k e) (t : B k) : Station F e :=
  ⟨p.width t, fun x => p.value t (fun s i => x ⟨s, i⟩)⟩

def blank [One F] : Station F e := ⟨fun _ => 0, fun _ => 1⟩

abbrev Pins (s : Station F e) := Σ j, Fin (s.width j)

variable (s : Station F e) (index : B e ↪ B f)

private def size := Function.extend index s.width (fun _ => 0)

private theorem size_at (i : B e) : s.size index (index i) = s.width i :=
  index.injective.extend_apply _ _ _

private def embed : s.Pins ≃ (Σ j, Fin (s.size index j)) := by
  let g : s.Pins ↪ (Σ j, Fin (s.size index j)) :=
    Function.Embedding.sigmaMap index (fun i => (finCongr (s.size_at index i).symm).toEmbedding)
  refine Equiv.ofBijective g ⟨g.injective, ?_⟩
  rintro ⟨j, i⟩
  by_cases h : j ∈ Set.range index
  · obtain ⟨t, rfl⟩ := h
    exact ⟨⟨t, i.cast (s.size_at index t)⟩, rfl⟩
  · have hz : s.size index j = 0 := Function.extend_apply' _ _ _ h
    exact Fin.elim0 (i.cast hz)

def enlarge : Station F f := ⟨s.size index, fun x => s.value (x ∘ s.embed index)⟩

variable {s index} {t : Station F f} (h : t = s.enlarge index)

def ports : s.Pins ≃ t.Pins := h.symm ▸ s.embed index

theorem ports_at (j : s.Pins) :
    (ports h j).1 = index j.1 ∧ (ports h j).2.val = j.2.val := by
  subst t
  exact ⟨rfl, rfl⟩

theorem eval_at (x : t.Pins → Bool) : t.value x = s.value (x ∘ ports h) := by
  subst t
  rfl

include h in
theorem width_at (j : B e) : t.width (index j) = s.width j := by rw [h]; exact s.size_at index j

end Station
end Unification.OmegaNetworks.Compression.Assembly.Attachment
end

/-!
# The label of a reattached occurrence

One core table is selected per occurrence. Each frozen station keeps
its old table selector and station number. New peer indices refer to
a common neighbor list and carry no global host names.
-/

noncomputable section
namespace Unification.OmegaNetworks.Compression.Assembly.Attachment
open Coloring Packing
open scoped Classical

variable {F : Type} {D : Template F} (A : Attachment D) (Y : Template F) (k : ℕ)

abbrev spanBits := max A.e Y.scheme.e
def inner : B Y.scheme.e ↪ B (A.spanBits Y) := Fin.castLEEmb (Nat.pow_le_pow_right (by decide) (le_max_right ..))
def outer : B A.e ↪ B (A.spanBits Y) := Fin.castLEEmb (Nat.pow_le_pow_right (by decide) (le_max_left ..))

abbrev member := Format.pair .bit (.pair (.addr A.ℓ) (.addr A.k))
abbrev endpoint := Format.pair (.addr Y.scheme.d) (.pair (.addr k) (.addr (A.spanBits Y)))
abbrev contact := Format.pair .bit (.pair .bit (A.endpoint Y k))
abbrev record := Format.pair (.addr Y.scheme.ℓ) (.vec k (A.member.pair (.vec (A.spanBits Y) (A.contact Y k))))

abbrev Links := Place Y k × B (A.spanBits Y) → Bool × Option (A.endpoint Y k).obj

def point (p : Bool × Option (A.endpoint Y k).obj) : (A.contact Y k).obj :=
  (p.1, p.2.isSome, p.2.getD (0, 0, 0))

variable [Field F]

def station (r : (A.record Y k).obj) (j : B k) : Station F (A.spanBits Y) :=
  let t := (r.2 j).1
  if t.1 then
    if j = 0 then (Station.ofPattern (Y.scheme.decode r.1) 0).enlarge (A.inner Y)
    else (Station.ofPattern (A.decode t.2.1) t.2.2).enlarge (A.outer Y)
  else Station.blank

def pattern (r : (A.record Y k).obj) : Pattern F Y.scheme.d k (A.spanBits Y) where
  width j := (A.station Y k r j).width
  direction j l := ((r.2 j).2 l).1
  peer j l :=
    let p := (r.2 j).2 l
    if p.2.1 ∧ 0 < (A.station Y k r j).width l then some p.2.2 else none
  value j x := (A.station Y k r j).value (fun p => x p.1 p.2)

abbrev transport : Attachment Y where
  k := k
  e := A.spanBits Y
  ℓ := (A.record Y k).width
  decode := A.pattern Y k ∘ (A.record Y k).serial.symm
  live i j := (((A.record Y k).serial.symm i).2 j).1.1
  charge i j :=
    let t := (((A.record Y k).serial.symm i).2 j).1
    if j ≠ 0 ∧ t.1 then A.charge t.2.1 t.2.2 else 0
  coreSpan := A.inner Y

namespace Relocation
variable {A Y k} (R : A.Relocation Y k) (r : A.format.obj) (s : Y.format.obj)
    (active : B Y.scheme.m → B Y.scheme.h → Bool) (links : A.Links Y k)

def origin (j : Place Y k) : A.member.obj :=
  if j.2.2 = 0 then (active j.1 j.2.1, 0, 0) else
    (R.kept r j).elim (false, 0, 0) (fun v => (true, r.2 v.1 v.2.1, v.2.2))

def localRecord (i : B Y.scheme.m) (t : B Y.scheme.h) : (A.record Y k).obj :=
  ((s.1 i).2 t, fun j => (R.origin r active (i, t, j), fun l => A.point Y k (links ((i, t, j), l))))

def write : (A.transport Y k).format.obj :=
  (s, fun i t => (A.record Y k).serial (R.localRecord r s active links i t))

local notation "U" => A.transport Y k
local notation "w" => R.write r s active links
local notation "out" => rows U w

theorem shape (j : Place Y k) :
    Station.ofPattern ((U).scheme.pattern out j) j.2.2 =
      A.station Y k (R.localRecord r s active links j.1 j.2.1) j.2.2 := by
  change Station.ofPattern (A.pattern Y k ((A.record Y k).serial.symm ((A.record Y k).serial _))) _ = _
  rw [Equiv.symm_apply_apply]
  rfl

theorem live_at (j : Place Y k) :
    (U).live ((w).2 j.1 j.2.1) j.2.2 = (R.origin r active j).1 := by
  simp only [transport, write, Equiv.symm_apply_apply]
  rfl

theorem direction_at (j : (U).scheme.Span) : (U).scheme.direction out j = (links j).1 := by
  simp only [Scheme.direction, Scheme.pattern, scheme, rows, transport, write, Function.comp_apply, Equiv.symm_apply_apply]
  rfl

def resolve (j : Place Y k) (p : (A.endpoint Y k).obj) : (U).scheme.Span :=
  ((Y.nav s j.1 p.1, j.2.1, p.2.1), p.2.2)

theorem peer_at (j : (U).scheme.Span) : (U).scheme.peer out j =
    if 0 < (U).scheme.width out j then (links j).2.map (resolve s j.1) else none := by
  simp only [Scheme.peer, Scheme.width, Scheme.pattern, scheme, rows, transport, write, Function.comp_apply, Equiv.symm_apply_apply]
  let u := A.station Y k (R.localRecord r s active links j.1.1 j.1.2.1) j.1.2.2
  change (if (links j).2.isSome ∧ 0 < u.width j.2 then some ((links j).2.getD (0, 0, 0)) else none).map
    (resolve s j.1) = if 0 < u.width j.2 then (links j).2.map (resolve s j.1) else none
  cases (links j).2 <;> by_cases h : 0 < u.width j.2 <;> simp [h]

end Relocation
end Unification.OmegaNetworks.Compression.Assembly.Attachment
end

/-!
# Finding the new peer of a tether

A core exterior span points to its previous core span. A frozen
span points to its previous station and keeps its span number.
Compare these names to the old peer name over the new neighbor list.
-/

noncomputable section
namespace Unification.OmegaNetworks.Compression.Assembly.Attachment
open Coloring Packing Compression.BatchDescent
open scoped Classical

variable {F : Type} {D Y : Template F} (A : Attachment D) {k m : ℕ}

def fromCore (j : D.scheme.Span) : A.scheme.Span :=
  ((j.1.1, j.1.2.1, 0), A.coreSpan j.2)

namespace Relocation
variable [Field F] {A} (R : A.Relocation Y k) (r : A.format.obj) (s : Y.format.obj)
    (M : Trail.Move D.scheme Y.scheme m)

local notation "U" => A.transport Y k
local notation "Sp" => Scheme.Span (scheme U)

def previous (j : Sp) : Option A.scheme.Span :=
  if j.1.2.2 = 0 then
    Function.extend (A.inner Y) (fun t => (M.previous ((j.1.1, j.1.2.1, 0), t)).map A.fromCore)
      (fun _ => none) j.2
  else Function.extend (A.outer Y) (fun t => (R.kept r j.1).map (fun z => (z, t))) (fun _ => none) j.2

def seek {X : Type} (test : X → Bool) : Option X :=
  if h : ∃ i, test i = true then some h.choose else none

def internal (j : Sp) : Bool × Option (A.endpoint Y k).obj :=
  let p := Y.scheme.decode ((s.1 j.1.1).2 j.1.2.1)
  Function.extend (A.inner Y) (fun t =>
    (p.direction 0 t, (p.peer 0 t).map (fun x => (x.1, 0, A.inner Y x.2.2)))) (fun _ => (false, none)) j.2

def links : A.Links Y k := fun j =>
  match R.previous r M j with
  | none => internal s j
  | some w => (A.scheme.direction (A.rows r) w, (A.scheme.peer (A.rows r) w).bind fun v =>
      seek (fun i => decide (R.previous r M (resolve s j.1 i) = some v)))

theorem previous_core (j : Y.scheme.Span) (h : j.1.2.2 = 0) :
    R.previous r M ((U).fromCore j) = (M.previous j).map A.fromCore := by
  rcases j with ⟨⟨x, y, z⟩, t⟩
  change z = 0 at h
  subst z
  simp only [previous, fromCore, ↓reduceIte, transport, (A.inner Y).injective.extend_apply]

theorem previous_frozen (j : Place Y k) (t : B A.e) (h : j.2.2 ≠ 0) :
    R.previous r M (j, A.outer Y t) = (R.kept r j).map (fun z => (z, t)) := by
  unfold previous
  rw [ite_eq_right h, (A.outer Y).injective.extend_apply]

theorem native (j : Y.scheme.Span) (hz : j.1.2.2 = 0) (he : M.previous j = none) :
    let p := (U).fromCore j
    (R.links r s M p).1 = Y.scheme.direction s.1 j ∧
      (R.links r s M p).2.map (resolve s p.1) = (Y.scheme.peer s.1 j).map (U).fromCore := by
  intro p
  have hp : R.previous r M p = none := by rw [show p = (U).fromCore j from rfl, previous_core _ _ _ _ hz, he]; rfl
  simp only [links, hp, internal]
  rcases j with ⟨⟨x, y, z⟩, t⟩
  change z = 0 at hz
  subst z
  simp only [p, fromCore, transport, (A.inner Y).injective.extend_apply, Scheme.direction, Scheme.pattern, Scheme.peer]
  cases (Y.scheme.decode ((s.1 x).2 y)).peer 0 t <;> exact ⟨True.intro, rfl⟩

theorem detached {j : Sp} {w : A.scheme.Span} (hj : R.previous r M j = some w)
    (he : A.scheme.peer (A.rows r) w = none) :
    R.links r s M j = (A.scheme.direction (A.rows r) w, none) := by
  simp only [links, hj, he, Option.bind_none]

theorem linked {j l : Sp} {w v : A.scheme.Span} (hj : R.previous r M j = some w)
    (he : A.scheme.peer (A.rows r) w = some v)
    (hl : ∀ x, R.previous r M x = some v ↔ x = l)
    (reach : ∃ i, resolve s j.1 i = l) :
    (R.links r s M j).1 = A.scheme.direction (A.rows r) w ∧
      (R.links r s M j).2.map (resolve s j.1) = some l := by
  simp only [links, hj, he, Option.bind_some, true_and]
  have hit : ∃ i, decide (R.previous r M (resolve s j.1 i) = some v) = true := by
    simpa only [decide_eq_true_eq, hl] using reach
  rw [seek, dite_eq_left hit, Option.map_some]
  exact congrArg some ((hl _).mp (of_decide_eq_true hit.choose_spec))

end Relocation
end Unification.OmegaNetworks.Compression.Assembly.Attachment
end

/-! # Occupied station slots in a moved attachment -/

noncomputable section
namespace Unification.OmegaNetworks.Compression.Assembly.Attachment.Relocation
open Coloring Packing
open scoped Classical

variable {F T : Type} [Field F] [Fintype T] {D Y : Template F} {A : Attachment D} {k : ℕ}
  {x y a b : Wire} {u v : ℕ} {L : Fringe x y T} {G : HostNet F L D.scheme.h u}
  {H : HostNet F L Y.scheme.h v} {Z : Border F T a b x y} {r : A.format.obj} {s : Y.format.obj}
  {R : A.Relocation Y k} {q : A.Encloses r G Z} (p : Y.Encodes s H) (slot : T → B k)

def WriteActive (live : B Y.scheme.m → B Y.scheme.h → Bool) : Prop :=
  ∀ i j, live i j = true ↔ (i, j, 0) ∈ Set.range p.post.vertex

def core (i : H.diagram.V) : Place Y k := (p.post.host (H.units.place i).1, p.post.block (H.units.place i).2, 0)
def frozen (t : T) : Place Y k := (p.post.host (H.park t).1, p.post.block (H.park t).2, slot t)

namespace Moves
variable {p slot} (h : R.Moves q p slot)

include h in
theorem kept_at (t : T) : R.kept r (frozen p slot t) = some (q.pres.vertex (.inr t)) :=
  (R.kept_iff q p slot h _ t).mpr rfl

def vertex : (Z.attach H.diagram).V ↪ Place Y k where
  toFun := Sum.elim (core p) (frozen p slot)
  inj' := by
    rintro (i|t) (j|w) he
    · have hi := congrArg (fun x : Place Y k => (x.1, x.2.1, (0 : B Y.scheme.k))) he
      exact congrArg Sum.inl (p.post.vertex.injective ((p.post.vertex_eq i).trans (hi.trans (p.post.vertex_eq j).symm)))
    · exact (h.positive w (congrArg (fun x => x.2.2) he).symm).elim
    · exact (h.positive t (congrArg (fun x => x.2.2) he)).elim
    · exact congrArg Sum.inr (Sum.inr.inj (q.pres.vertex.injective (Option.some.inj
        ((h.kept_at t).symm.trans ((congrArg (R.kept r) he).trans (h.kept_at w))))))

variable {live : B Y.scheme.m → B Y.scheme.h → Bool} (ok : WriteActive p live)
  (links : A.Links Y k)

include ok in
theorem core_origin (i : H.diagram.V) : R.origin r live (h.vertex (.inl i)) = (true, 0, 0) := by
  have he := (ok _ _).mpr ⟨i, p.post.vertex_eq i⟩
  change R.origin r live (core p i) = _
  simp only [origin, core, ↓reduceIte, he]

theorem frozen_origin (t : T) :
    R.origin r live (h.vertex (.inr t)) =
      (true, r.2 (q.pres.vertex (.inr t)).1 (q.pres.vertex (.inr t)).2.1, (q.pres.vertex (.inr t)).2.2) := by
  change R.origin r live (frozen p slot t) = _
  rw [origin, ite_eq_right (show (frozen p slot t).2.2 ≠ 0 from h.positive t), h.kept_at]
  rfl

include ok in
theorem in_range (j : Place Y k) : (R.origin r live j).1 = true ↔ j ∈ Set.range h.vertex := by
  constructor
  · intro hj
    by_cases hz : j.2.2 = 0
    · rw [origin, ite_eq_left hz] at hj
      obtain ⟨i, hi⟩ := (ok _ _).mp hj
      rw [p.post.vertex_eq] at hi
      have hi₁ := congrArg Prod.fst hi
      have hi₂ := congrArg (fun x => x.2.1) hi
      exact ⟨.inl i, Prod.ext hi₁ (Prod.ext hi₂ hz.symm)⟩
    · rw [origin, ite_eq_right hz] at hj
      cases he : R.kept r j with
      | none => rw [he] at hj; cases hj
      | some z =>
        obtain ⟨t, rfl⟩ := R.active q j z he
        exact ⟨.inr t, ((R.kept_iff q p slot h j t).mp he).symm⟩
  · rintro ⟨i|t, rfl⟩
    · rw [h.core_origin ok]
    · rw [h.frozen_origin]

include h in
theorem charge (t : T) : (A.transport Y k).charge ((R.write r s live links).2
    (p.post.host (H.park t).1) (p.post.block (H.park t).2)) (slot t) = L.charge t := by
  simp only [transport, write, Equiv.symm_apply_apply, localRecord]
  have he := h.frozen_origin (live := live) t
  rw [q.frozen] at he
  change R.origin r live (_, _, _) = _ at he
  rw [he, ite_eq_left ⟨h.positive t, rfl⟩]
  exact q.charge t

end Moves
end Unification.OmegaNetworks.Compression.Assembly.Attachment.Relocation
end

/-!
# Short queries for the old attachment records

Each new core span and each candidate frozen station reads at most
one old label. A host index on a query refers to a shared list of
sources, including the parent itself.
-/

noncomputable section
namespace Unification.OmegaNetworks.Compression.Assembly.Attachment
open Coloring Packing Compression.BatchDescent
open scoped Classical

variable {F : Type} {D Y : Template F} (A : Attachment D) (Y : Template F) (k p : ℕ)

abbrev depth := max Y.scheme.e k + 1
abbrev Item := B Y.scheme.e ⊕ B k

def request : Item Y k ↪ B (depth Y k) :=
  Classical.choice (Function.Embedding.nonempty_of_card_le (by
    simp only [Fintype.card_sum, Fintype.card_fin, depth, pow_succ]
    rw [Nat.mul_two]
    exact Nat.add_le_add (Nat.pow_le_pow_right (by decide) (le_max_left ..))
      (Nat.pow_le_pow_right (by decide) (le_max_right ..))))

abbrev orders := Format.pair (.vec Y.scheme.e (Trail.pointer D.scheme p)) (.vec k A.pointer)
abbrev ticket := Format.pair (.addr Y.scheme.ℓ) (.pair .bit (A.orders Y k p))
abbrev ask := Format.vec (depth Y k) (.pair (.addr p) (.addr D.scheme.h))
abbrev bundle := (A.ticket Y k p).pair (.vec (depth Y k) (.addr A.ℓ))

variable {Y k p}

def question (self : B p) (x : (A.ticket Y k p).obj) : (ask (D := D) Y k p).obj :=
  Function.extend (request Y k) (Sum.elim
    (fun i => ((x.2.2.1 i).2.1, (x.2.2.1 i).2.2.1))
    (fun j => (self, (x.2.2.2 j).2.1))) (fun _ => (self, 0))

variable {A}

structure Query (A : Attachment D) (Y : Template F) (k p : ℕ) where
  R : A.Relocation Y k
  M : Trail.Move D.scheme Y.scheme p
  old : A.format.obj
  fresh : Y.format.obj
  active : B Y.scheme.m → B Y.scheme.h → Bool

namespace Query
variable (q : Query A Y k p) (self : B p) (i : B Y.scheme.m) (j : B Y.scheme.h)

def ticketAt : (A.ticket Y k p).obj :=
  ((q.fresh.1 i).2 j, q.active i j, q.M.commands i j 0, q.R.flags i j)

def received : (A.bundle Y k p).obj :=
  (q.ticketAt i j, fun a =>
    let b := A.question self (q.ticketAt i j) a
    q.old.2 (q.M.nav i b.1) b.2)

theorem answer_core (l : B Y.scheme.e) (w : B p × Trail.Stub D.scheme)
    (hw : q.M.read ((i, j, 0), l) = some w) :
    (q.received self i j).2 (request Y k (.inl l)) = q.old.2 (q.M.nav i w.1) w.2.1 := by
  simp only [received, question, (request Y k).injective.extend_apply, Sum.elim_inl, ticketAt, Trail.Move.commands, hw]
  rfl

theorem answer_slot (hl : q.M.nav i self = q.R.parent i) (l : B k) (w : B D.scheme.h × B A.k)
    (hw : q.R.prev i j l = some w) :
    (q.received self i j).2 (request Y k (.inr l)) = q.old.2 (q.R.parent i) w.1 := by
  simp only [received, question, (request Y k).injective.extend_apply, Sum.elim_inr, ticketAt, Relocation.flags, hw, hl]
  rfl

end Query
end Unification.OmegaNetworks.Compression.Assembly.Attachment
end

/-! # Pin bijections for the retained border and the new core -/

noncomputable section
namespace Unification.OmegaNetworks.Compression.Assembly.Attachment
open Coloring Packing
open scoped Classical

def atVertex {F : Type} (S : Scheme F) (s : S.format.obj) (i : S.Vtx) :=
  Station.ofPattern (S.pattern s i) i.2.2

namespace Relocation.Moves
variable {F T : Type} [Field F] [Fintype T] {D Y : Template F} {A : Attachment D} {k : ℕ}
  {x y a b : Wire} {u v : ℕ} {L : Fringe x y T} {G : HostNet F L D.scheme.h u}
  {H : HostNet F L Y.scheme.h v} {Z : Border F T a b x y} {r : A.format.obj} {s : Y.format.obj}
  {R : A.Relocation Y k} {q : A.Encloses r G Z} {p : Y.Encodes s H} {slot : T → B k}
  (h : R.Moves q p slot) {live : B Y.scheme.m → B Y.scheme.h → Bool}
  (ok : WriteActive p live) (links : A.Links Y k)

local notation "W" => scheme (A.transport Y k)
local notation "out" => rows (A.transport Y k) (R.write r s live links)

include ok in
theorem core_shape (i : H.diagram.V) :
    atVertex W out (h.vertex (.inl i)) =
      (atVertex Y.scheme s.1 (p.post.vertex i)).enlarge (A.inner Y) := by
  unfold atVertex
  rw [R.shape, p.post.vertex_eq]
  simp only [station, localRecord, Prod.mk.eta, h.core_origin ok, ↓reduceIte]
  rfl

theorem outer_shape (i : T) :
    atVertex W out (h.vertex (.inr i)) =
      (atVertex A.scheme (A.rows r) (q.pres.vertex (.inr i))).enlarge (A.outer Y) := by
  unfold atVertex
  rw [R.shape]
  have hi : (h.vertex (.inr i)).2.2 ≠ 0 := h.positive i
  simp only [station, localRecord, Prod.mk.eta, h.frozen_origin, ite_eq_right hi, ↓reduceIte]
  rfl

include ok in
theorem blank_shape (j : Place Y k) (hj : j ∉ Set.range h.vertex) :
    atVertex W out j = Station.blank := by
  unfold atVertex
  rw [R.shape]
  have hf := mt (h.in_range ok j).mp hj
  simp only [station, localRecord, Prod.mk.eta, ite_eq_right hf]

def seating : (W).Seating out (Z.attach H.diagram) where
  vertex := h.vertex
  pin
    | .inl i => (p.post.pin i).trans (Station.ports (h.core_shape ok links i))
    | .inr i => (q.pres.pin (.inr i)).trans (Station.ports (h.outer_shape links i))
  cover j := by
    by_contra! he
    have ht := h.blank_shape ok links j.1.1 (by rintro ⟨a, ha⟩; exact he a ha)
    have hw : (W).width out j.1 = 0 := congrArg (fun c => c.width j.1.2) ht
    exact Fin.elim0 (j.2.cast hw)
  sample := by
    rintro (v|t) q'
    · exact (Station.eval_at (h.core_shape ok links v) q').trans (p.post.sample v _)
    · exact (Station.eval_at (h.outer_shape links t) q').trans (q.pres.sample (.inr t) _)
  vacant j hj := by
    change ∀ t, (atVertex W out j).value t = 1
    rw [h.blank_shape ok links j hj]
    exact fun _ => rfl

theorem core_pin (i : H.diagram.V) (j : H.diagram.Port i) :
    ((h.seating ok links).pin (.inl i) j).1 = A.inner Y (p.post.pin i j).1 ∧
    ((h.seating ok links).pin (.inl i) j).2.val = (p.post.pin i j).2.val :=
  Station.ports_at (h.core_shape ok links i) (p.post.pin i j)

theorem outer_pin (i : T) (j : (Z.attach G.diagram).Port (.inr i)) :
    ((h.seating ok links).pin (.inr i) j).1 = A.outer Y (q.pres.pin (.inr i) j).1 ∧
    ((h.seating ok links).pin (.inr i) j).2.val = (q.pres.pin (.inr i) j).2.val :=
  Station.ports_at (h.outer_shape links i) (q.pres.pin (.inr i) j)

end Relocation.Moves
end Unification.OmegaNetworks.Compression.Assembly.Attachment
end

/-! # Following the ordered bits from both sides of an attachment -/

noncomputable section
namespace Unification.OmegaNetworks.Compression
open Coloring Packing
open scoped Classical

variable {F T : Type} [Fintype T] {x y a b : Wire}

namespace Packing.Border
variable (Z : Border F T a b x y) (G : Diagram F x y)

def coreEnd : G.End → (Z.attach G).End
  | .inl (.inl i) => .inl (.inr (.inr (.inl i)))
  | .inr (.inl i) => .inr (.inr (.inr (.inr i)))
  | .inl (.inr e) => .inl (.inr (.inl e))
  | .inr (.inr e) => .inr (.inr (.inl e))

theorem core_port (i : G.V) (j : G.Port i) :
    Z.coreEnd G (G.portEquiv ⟨i, j⟩) = (Z.attach G).portEquiv ⟨.inl i, j⟩ := by
  rcases j with j|j
  · change Z.coreEnd G (.inl (G.src ⟨i, j⟩)) = .inl (merge _ _ _ _ (.inl (G.src ⟨i, j⟩)))
    cases G.src ⟨i, j⟩ <;> rfl
  · change Z.coreEnd G (.inr (G.dst ⟨i, j⟩)) =
      .inr (Sum.map id (Sum.map id Sum.swap) (merge _ _ _ _ (.inl (G.dst ⟨i, j⟩))))
    cases G.dst ⟨i, j⟩ <;> rfl

abbrev Ends (a b x y : Wire) := (slots a ⊕ slots y) ⊕ (slots b ⊕ slots x)

def outerEnd : Ends a b x y → (Z.attach G).End
  | .inl (.inl i) => .inl (.inl i)
  | .inr (.inl i) => .inr (.inl i)
  | .inl (.inr i) => .inl (.inr (.inr (.inr i)))
  | .inr (.inr i) => .inr (.inr (.inr (.inl i)))

def ports : (Σ i, Transcript.Ports (Z.table i)) ≃ Ends a b x y :=
  (Equiv.sigmaSumDistrib _ _).trans (Z.src.sumCongr Z.dst)

def owner (i : Ends a b x y) := (Z.ports.symm i).1

theorem outer_port (i : T) (j : Transcript.Ports (Z.table i)) :
    Z.outerEnd G (Z.ports ⟨i, j⟩) = (Z.attach G).portEquiv ⟨.inr i, j⟩ := by
  rcases j with j|j
  · change Z.outerEnd G (.inl (Z.src ⟨i, j⟩)) = .inl (merge _ _ _ _ (.inr (Z.src ⟨i, j⟩)))
    cases Z.src ⟨i, j⟩ <;> rfl
  · change Z.outerEnd G (.inr (Z.dst ⟨i, j⟩)) =
      .inr (Sum.map id (Sum.map id Sum.swap) (merge _ _ _ _ (.inr (Z.dst ⟨i, j⟩))))
    cases Z.dst ⟨i, j⟩ <;> rfl

def other : slots x ⊕ slots y → Ends a b x y
  | .inl i => .inr (.inr i)
  | .inr i => .inl (.inr i)

omit [Fintype T] in
theorem owner_other (i : slots x ⊕ slots y) : Z.owner (other i) = Z.tensor i := by cases i <;> rfl

end Packing.Border

namespace Assembly.Attachment
variable [Field F] {D Y : Template F} {A : Attachment D} {k : ℕ}
  {u v : ℕ} {L : Fringe x y T} {G : HostNet F L D.scheme.h u}
  {H : HostNet F L Y.scheme.h v} {Z : Border F T a b x y} {r : A.format.obj} {s : Y.format.obj}
  {R : A.Relocation Y k} (q : A.Encloses r G Z) {p : Y.Encodes s H} {slot : T → B k}

theorem Encloses.core_end (i : G.diagram.End) :
    let e := q.pres.toSeating.ends (Z.coreEnd G.diagram i)
    let f := q.core.post.toSeating.ends i
    e.1 = A.fromCore f.1 ∧ e.2.val = f.2.val := by
  obtain ⟨⟨w, j⟩, rfl⟩ := G.diagram.portEquiv.surjective i
  erw [Z.core_port, q.pres.toSeating.ends_at, q.core.post.toSeating.ends_at]
  have hv := q.internal w
  have hp := q.core.post.vertex_eq w
  exact ⟨Prod.ext (hv.trans (congrArg (fun z => (z.1, z.2.1, (0 : B A.k))) hp.symm))
    (q.ordered w j).1, (q.ordered w j).2⟩

theorem Encloses.outer_end (i : Border.Ends a b x y) :
    (q.pres.toSeating.ends (Z.outerEnd G.diagram i)).1.1 = q.pres.vertex (.inr (Z.owner i)) := by
  obtain ⟨⟨w, j⟩, rfl⟩ := Z.ports.surjective i
  erw [Z.outer_port, q.pres.toSeating.ends_at, Border.owner, Equiv.symm_apply_apply]
  rfl

namespace Relocation.Moves
variable {q} (h : R.Moves q p slot) {live : B Y.scheme.m → B Y.scheme.h → Bool}
  (ok : WriteActive p live) (links : A.Links Y k)

theorem core_end (i : H.diagram.End) :
    let e := (h.seating ok links).ends (Z.coreEnd H.diagram i)
    let f := p.post.toSeating.ends i
    e.1 = (A.transport Y k).fromCore f.1 ∧ e.2.val = f.2.val := by
  obtain ⟨⟨w, j⟩, rfl⟩ := H.diagram.portEquiv.surjective i
  erw [Z.core_port, (h.seating ok links).ends_at, p.post.toSeating.ends_at]
  have hv := congrArg (fun z => (z.1, z.2.1, (0 : B k))) (p.post.vertex_eq w).symm
  exact ⟨Prod.ext hv (h.core_pin ok links w j).1, (h.core_pin ok links w j).2⟩

theorem outer_end (i : Border.Ends a b x y) :
    let e := (h.seating ok links).ends (Z.outerEnd H.diagram i)
    let f := q.pres.toSeating.ends (Z.outerEnd G.diagram i)
    e.1 = (frozen p slot (Z.owner i), A.outer Y f.1.2) ∧ e.2.val = f.2.val := by
  obtain ⟨⟨w, j⟩, rfl⟩ := Z.ports.surjective i
  erw [Z.outer_port, Z.outer_port, (h.seating ok links).ends_at, q.pres.toSeating.ends_at, Border.owner, Equiv.symm_apply_apply]
  exact ⟨Prod.ext rfl (h.outer_pin ok links w j).1, (h.outer_pin ok links w j).2⟩

end Relocation.Moves
end Assembly.Attachment
end Unification.OmegaNetworks.Compression
end
