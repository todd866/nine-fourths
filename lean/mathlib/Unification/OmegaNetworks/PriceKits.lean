-- SPDX-License-Identifier: Apache-2.0
-- Adapted to the local tensor and price definitions.
import Unification.OmegaNetworks.PriceHubs

open Unification.OmegaNetworks.Compression.Rounds



/-! # Number of public chunk-energy choices -/

noncomputable section
namespace Unification.OmegaNetworks.Compression.Sphere.Layout
open Classical Finset

private theorem card_shapes {I : Type} [Fintype I] [DecidableEq I] (M L : ℕ)
    (e : I → ℕ) (he : ∀ i, e i ≤ L) :
    Fintype.card (Shapes M e) ≤ (L + 1) ^ (M * Fintype.card I) := by
  let f (p : Shapes M e) (i : I) (j : Fin M) : Fin (L + 1) :=
    Fin.castLE (Nat.succ_le_succ (he i)) ((p i).val j)
  have hinj : Function.Injective f := by
    intro p q h
    funext i
    apply Subtype.ext
    funext j
    apply Fin.ext
    exact congrArg (fun a => (a i j).val) h
  simpa [Fintype.card_fun, pow_mul] using Fintype.card_le_of_injective f hinj

variable {F T X E V : Type} [Field F] [Fintype E] [Fintype V] {M r t : ℕ}
  (C : V → Surface.Cell F (M * r) (M * t) T E X) (d : E → ℕ)

omit [Field F] in
theorem card_profile (L : ℕ) (hd : ∀ i, d i ≤ L)
    (ha : ∀ i, (item C i).a ≤ L) (hb : ∀ i, (item C i).b ≤ L) :
    Fintype.card (Profile C d) ≤ (L + 1) ^ (M * (Fintype.card E + 2 * Fintype.card (Place C))) := by
  have h₁ := card_shapes M L (firstEnergy C d) (by rintro (i|i); exact hd i; exact ha i)
  have h₂ := card_shapes M L (secondEnergy C) hb
  have he := Nat.mul_le_mul h₁ h₂
  rw [← pow_add, Fintype.card_sum] at he
  rw [Fintype.card_prod]
  convert he using 1
  congr 1
  ring

end Unification.OmegaNetworks.Compression.Sphere.Layout
end/-!
# Finite keys for the motion history

A cell's private selector has its original name. Each new ordinary
residue wire is numbered by the previous stack length.
-/

noncomputable section
namespace Unification.OmegaNetworks.Compression.Sphere.Layout
open scoped Classical
open Finset Surface

abbrev Key (V : Type) (ns : List ℕ) := V ⊕ Fin ns.length

namespace Key
variable {V : Type}

def name (ns : List ℕ) : Key V ns ↪ V ⊕ ℕ :=
  (Function.Embedding.refl _).sumMap ⟨Fin.val, Fin.val_injective⟩

theorem available (ns : List ℕ) (i : Key V ns) : Surface.available ns.length (name ns i) := by
  cases i with
  | inl _ => exact trivial
  | inr i => exact i.isLt

theorem exists_name (ns : List ℕ) (i : V ⊕ ℕ) (hi : Surface.available ns.length i) :
    ∃ j, name ns j = i := by
  cases i with
  | inl i => exact ⟨.inl i, rfl⟩
  | inr i => exact ⟨.inr ⟨i, hi⟩, rfl⟩

def filter [Fintype V] (ns : List ℕ) (s : Finset (V ⊕ ℕ)) : Finset (Key V ns) :=
  univ.filter fun i => name ns i ∈ s

@[simp] theorem mem_filter [Fintype V] {ns : List ℕ} {s : Finset (V ⊕ ℕ)} {i : Key V ns} :
    i ∈ filter ns s ↔ name ns i ∈ s := by simp [filter]

theorem card_filter [Fintype V] (ns : List ℕ) (s : Finset (V ⊕ ℕ)) :
    (filter ns s).card ≤ s.card := by
  rw [← card_map (name ns)]
  apply card_le_card
  rintro _ he
  obtain ⟨i, hi, rfl⟩ := mem_map.mp he
  exact mem_filter.mp hi

def order : (ns : List ℕ) → Fin ns.length → ℕ
  | [] => Fin.elim0
  | n :: ns => Fin.snoc (order ns) n

theorem order_mem (ns : List ℕ) (i : Fin ns.length) : order ns i ∈ ns := by
  induction ns with
  | nil => exact i.elim0
  | cons n ns ih =>
    induction i using Fin.lastCases with
    | last => simp [order]
    | cast i => simp [order, ih i]

def alphabet (Y : Alphabet V) (t : ℕ) (ns : List ℕ) : Alphabet (Key V ns) where
  state := Sum.elim Y.state fun j => Level t (order ns j)
  fs := Sum.rec Y.fs (fun j => inferInstanceAs (Fintype (Level t (order ns j))))
  width := Sum.elim Y.width fun j => Chunk.width t (order ns j)
  code := Sum.rec Y.code (fun j => binaryCode (Level t (order ns j)) _ (Chunk.card_le t (order ns j)))

@[simp] theorem width_inl (Y : Alphabet V) (t : ℕ) (ns : List ℕ) (v : V) :
    (alphabet Y t ns).width (.inl v) = Y.width v := rfl

@[simp] theorem width_inr (Y : Alphabet V) (t : ℕ) (ns : List ℕ) (j : Fin ns.length) :
    (alphabet Y t ns).width (.inr j) = Chunk.width t (order ns j) := rfl

theorem width_le (Y : Alphabet V) (t : ℕ) (ns : List ℕ) (J : ℝ)
    (original : ∀ v, (Y.width v : ℝ) ≤ J)
    (residue : ∀ b ∈ ns, (Chunk.width t b : ℝ) ≤ J) (i : Key V ns) :
    ((alphabet Y t ns).width i : ℝ) ≤ J := by
  cases i with
  | inl v => exact original v
  | inr j => exact residue _ (order_mem ns j)

end Key
end Unification.OmegaNetworks.Compression.Sphere.Layout
end

/-! # Identifying the motion stack with independently named ordinary wires -/

noncomputable section
namespace Unification.OmegaNetworks.Compression.Sphere.Layout.Key
open Surface
open scoped Classical

variable {V X F : Type} {t : ℕ}

abbrev Values (t : ℕ) (ns : List ℕ) := ∀ i : Fin ns.length, Level t (order ns i)

def cut (n : ℕ) (ns : List ℕ) : Values t (n::ns) ≃ Values t ns × Level t n :=
  (Fin.snocEquiv (fun i => Level t (order (n::ns) i))).symm.trans
    ((Equiv.prodComm _ _).trans ((Equiv.piCongrRight fun i => Equiv.cast (by simp [order])).prodCongr
      (Equiv.cast (by simp [order]))))

def nest (x : X) : (ns : List ℕ) → Values t ns → Stack X t ns
  | [], _ => x
  | n::ns, z => (nest x ns (cut n ns z).1, (cut n ns z).2)

private theorem trace_nest [Field F] (x : X) (ns : List ℕ) (f : Stack X t ns → F) :
    traceStack t x ns f = ∑ z, f (nest x ns z) := by
  induction ns with
  | nil => simp [traceStack, nest, Values]
  | cons n ns ih =>
    rw [traceStack, ih, ← (cut (t := t) n ns).symm.sum_comp, Fintype.sum_prod_type]
    simp only [nest, Equiv.apply_symm_apply]

private theorem observe_nest (keys : V → X → X → Prop) (x y : X) (ns : List ℕ)
    (u : V ⊕ ℕ) (z z' : Values t ns)
    (orig : ∀ i, u = .inl i → keys i x y)
    (fresh : ∀ i : Fin ns.length, u = .inr i.val → z i = z' i) :
    Stage.Observe keys ns u (nest x ns z) (nest y ns z') := by
  induction ns with
  | nil => cases u with
    | inl i => exact orig i rfl
    | inr _ => exact trivial
  | cons n ns ih =>
    refine ⟨ih _ _ ?_, ?_⟩
    · intro i hi
      exact congrArg (Equiv.cast (by simp [order]) : Level t (order (n::ns) i.castSucc) ≃ _)
        (fresh i.castSucc hi)
    · intro hi
      exact congrArg (Equiv.cast (by simp [order]) : Level t (order (n::ns) (Fin.last ns.length)) ≃ _)
        (fresh (Fin.last ns.length) hi)

private theorem base_nest (x : X) (ns : List ℕ) (z : Values t ns) :
    Stage.base ns (nest x ns z) = x := by
  induction ns with
  | nil => rfl
  | cons n ns ih => exact ih _

variable (Y : Alphabet V) (t : ℕ) (ns : List ℕ)

def old (z : (alphabet Y t ns).State) : Y.State := fun i => z (.inl i)

/-- Fill the original parameters and unwind the numbered residue states
into the order in which the motion procedure produced them. -/
def stack (init : Y.State → X) (z : (alphabet Y t ns).State) : Stack X t ns :=
  nest (init (old Y t ns z)) ns (fun i => z (.inr i))

@[simp] theorem base_stack (init : Y.State → X) (z : (alphabet Y t ns).State) :
    Stage.base ns (stack Y t ns init z) = init (old Y t ns z) := base_nest _ _ _

theorem observe_stack (keys : V → X → X → Prop) (init init' : Y.State → X)
    (old_keys : ∀ v x y, x v = y v → keys v (init x) (init' y))
    (z z' : (alphabet Y t ns).State) (k : Key V ns) (hz : z k = z' k) :
    Stage.Observe keys ns (name ns k) (stack Y t ns init z) (stack Y t ns init' z') := by
  refine observe_nest _ _ _ _ _ _ _ ?_ ?_
  · intro i hi
    have he : k = .inl i := (name ns).injective hi
    subst k
    exact old_keys i _ _ hz
  · intro i hi
    have he : k = .inr i := (name ns).injective hi
    subst k
    exact hz

theorem sum_stack [Field F] [Fintype V] (init : Y.State → X) (f : Stack X t ns → F) :
    (∑ z, f (stack Y t ns init z)) = ∑ x : Y.State, traceStack t (init x) ns f := by
  let e : (alphabet Y t ns).State ≃ Y.State × Values t ns :=
    Equiv.sumPiEquivProdPi (alphabet Y t ns).state
  rw [← e.symm.sum_comp, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [trace_nest]
  rfl

end Unification.OmegaNetworks.Compression.Sphere.Layout.Key
end

/-! # From terminal stages to ordinary shared values -/

noncomputable section
namespace Unification.OmegaNetworks.Compression.Sphere.Layout.Key
open Surface Finset
open scoped Classical

variable {V E T F X : Type} {r t M : ℕ}

/-- Input data for the ordinary network before choosing a chunk layout. -/
structure Source (Y : Alphabet V) (a b : Wire) (S : Stage F r t T V E X) where
  src : E → V
  dst : E → V
  meets : ∀ v j, j ∈ (S.scene.cell v).ports → src j.1 = v ∨ dst j.1 = v
  tracks : Tracks src dst S.footprint S.hidden.length
  left : slots a → Place S.scene.cell
  right : slots b → Place S.scene.cell
  init : Val a → Val b → Y.State → X
  keys : V → X → X → Prop
  ext : T → X → X → Prop
  controls : S.Controls keys ext
  original : ∀ i x y z x' y' z', z i = z' i → keys i (init x y z) (init x' y' z')
  exterior : ∀ i j, (item S.scene.cell i).label.name = some j → ∀ x y z x' y' z',
    (∀ k, left k = i → bits a x k = bits a x' k) →
    (∀ k, right k = i → bits b y k = bits b y' k) → ext j (init x y z) (init x' y' z')

variable {Y : Alphabet V} {a b : Wire} [Fintype V]
  (S : Stage F (M * r) (M * t) T V E X) (A : Source Y a b S)

/-- Read only ordinary wires belonging to the station's footprint. -/
def share : Sharing S.scene.cell a b (alphabet Y (M * t) S.hidden) where
  src := A.src
  dst := A.dst
  meets := A.meets
  seen v := filter S.hidden (S.footprint v)
  reads i := filter S.hidden (item S.scene.cell i).label.reads
  within i _ h := mem_filter.mpr
    ((A.controls i.1 _ (List.get_mem _ i.2)).within (mem_filter.mp h))
  present k := by
    obtain ⟨v, hv⟩ := (A.tracks.present _).mpr (available S.hidden k)
    exact ⟨v, mem_filter.mpr hv⟩
  connected k v w hv hw := by
    simp only [mem_filter]
    exact A.tracks.connected _ _ _ (mem_filter.mp hv) (mem_filter.mp hw)
  left := A.left
  right := A.right
  param x y := stack Y (M * t) S.hidden (A.init x y)
  locality i x y z x' y' z' hx hy hz := by
    have ctrl := A.controls i.1 _ (List.get_mem _ i.2)
    apply ctrl.respects
    · intro j hj
      have hav := (A.tracks.present j).mp ⟨_, ctrl.within hj⟩
      obtain ⟨k, rfl⟩ := exists_name S.hidden j hav
      exact observe_stack Y (M * t) S.hidden A.keys _ _
        (fun v a b => A.original v x y a x' y' b) z z' k (hz k (mem_filter.mpr hj))
    · intro j hj
      rw [base_stack, base_stack]
      exact A.exterior i j hj _ _ _ _ _ _ hx hy

/-- Contracting the ordinary network sums all private keys and
residual wires, each with multiplicity one. -/
theorem eval_share [Field F] [Fintype E] (P : ℕ) (x : Val a) (y : Val b) :
    let B := (share S A).backdrop
    (∑ z : (share S A).State, (∏ v, B.base.station v x y z) * S.scene.value P (B.param x y z)) =
      ∑ i : Y.State, S.value P (A.init x y i) := by
  refine ((share S A).eval x y (S.scene.value P)).trans ?_
  refine Eq.trans ?_ (sum_stack Y (M * t) S.hidden (A.init x y) (S.scene.value P))
  exact sum_congr (by ext; simp) (fun _ _ => rfl)

end Unification.OmegaNetworks.Compression.Sphere.Layout.Key
end

/-! # Local operands of the emitted tables -/

noncomputable section
namespace Unification.OmegaNetworks.Compression.Sphere.Order.Rules
open Unification.OmegaNetworks.Compression.Sphere.Layout Finset Classical

variable {F U X E V K : Type} [Field F] [Fintype E] [Fintype V] [Fintype K] {M r t : ℕ}
  {C : V → Surface.Cell F (M * r) (M * t) U E X} {a b : Wire} {Y : Alphabet K}
  {S : Sharing C a b Y} (L : Rules S) {d : E → ℕ} (p : Profile C d) (P : ℕ)

abbrev Line (S : Sharing C a b Y) := S.Edge ⊕ (E × Fin M) ⊕ Layout.Grid M (Place C)
abbrev Vertex (S : Sharing C a b Y) := S.Vertex ⊕ Layout.Grid M V

def keyTag (k : K) : Y.state k ↪ Signal M r t :=
  (L.tag k).trans ⟨.key, fun _ _ h => Signal.key.inj h⟩

def frontTag (e : ℕ) : Level r e ↪ Signal M r t :=
  ⟨fun x => .front x.val, fun _ _ h => Subtype.ext (Signal.front.inj h)⟩

def backTag (e : ℕ) : Level t e ↪ Signal M r t :=
  ⟨fun x => .back x.val, fun _ _ h => Subtype.ext (Signal.back.inj h)⟩

def tagAt : (i : Line S) → (S.backdrop.emitted p P).state i ↪ Signal M r t
  | .inl e => L.keyTag e.1
  | .inr (.inl _) | .inr (.inr (.inl _)) => frontTag _
  | .inr (.inr (.inr _)) => backTag _

def program : Vertex S → Program F (Signal M r t)
  | .inl (.inl i) => load (L.label i)
  | .inl (.inr (.inl _)) => checkPairs
  | .inl (.inr (.inr _)) => fun _ _ _ => 1
  | .inr (.inl (v, _)) => chamber Signal.first ((firstList C v).map (firstPoint C P))
  | .inr (.inr (v, _)) => chamber Signal.second ((secondList C v).map (secondPoint C))

def reader (i : Place C) (j : {k // k ∈ L.reads i}) : Line S :=
  .inl ⟨j.val, .inr (.inr ⟨i, L.seen i j.val j.property⟩)⟩

def front (i : Place C) (j : Fin M) : Line S := .inr (.inr (.inl (i, j)))
def back (i : Place C) (j : Fin M) : Line S := .inr (.inr (.inr (i, j)))

def first (j : Fin M) : Marked C → Line S
  | .inl i => .inr (.inl (i.1, j))
  | .inr i => front i j

def operands : Vertex S → List (Line S)
  | .inl (.inl i) => (L.reads i).attach.map (L.reader i) ++ List.ofFn (front i) ++ List.ofFn (back i)
  | .inl (.inr (.inl v)) => (hubReads S v).map .inl
  | .inl (.inr (.inr _)) => []
  | .inr (.inl (v, j)) => (firstList C v).map (first j)
  | .inr (.inr (v, j)) => (secondList C v).map (fun i => back i j)

theorem incident (v : Vertex S) : ∀ i ∈ L.operands v,
    (S.backdrop.emitted p P).src i = v ∨ (S.backdrop.emitted p P).dst i = v := by
  rcases v with ((i|v|v) | (⟨v, j⟩|⟨v, j⟩))
  · simp only [operands, List.forall_mem_append, List.forall_mem_map, List.forall_mem_ofFn_iff]
    exact ⟨⟨fun _ _ => .inr rfl, fun _ => .inl rfl⟩, fun _ => .inl rfl⟩
  · simp only [operands, List.forall_mem_map]
    exact fun i hi => (hub_meets S v i hi).imp (congrArg Sum.inl) (congrArg Sum.inl)
  · simp [operands]
  · simp only [operands, firstList, secondList, List.forall_mem_map, List.forall_mem_append]
    refine ⟨fun _ _ => .inr rfl, fun k hk => ?_⟩
    let f (v : V) : Vertex S := .inr (.inl (v, j))
    exact (S.meets v k hk).imp (congrArg f) (congrArg f)
  · simp only [operands, secondList, List.forall_mem_map]
    exact fun _ _ => .inr rfl

variable (z : (S.backdrop.emitted p P).State)

private def value (j : Line S) := L.tagAt p P j (z j)

private def ordinary : S.State := fun i => z (.inl i)

private def links : p.Legs := fun i => z (.inr (.inr i))

private def seam : p.Seams := fun i => z (.inr (.inl i))

private def args (i : Place C) : Args M r t :=
  ((L.reads i).map (fun k => L.tag k (S.localState i (ordinary p P z) k)),
    fun j => ((links p P z) (.inl (i, j))).val, fun j => ((links p P z) (.inr (i, j))).val)

private theorem operands_item (i : Place C) :
    (L.operands (.inl (.inl i))).map (L.value p P z) = symbols (L.args p P z i) := by
  simp only [operands, symbols, args, List.map_append, List.map_map, List.map_ofFn]
  congr 2
  rw [← List.attach_map_val (l := L.reads i)]
  apply List.map_congr_left
  intro k _
  simp only [Function.comp_apply, Sharing.localState, dite_eq_left (L.seen i k.val k.property)]
  rfl

private theorem insert_eq (i : Place C) (x : Val a) (y : Val b) :
    p.insertion (links p P z) (S.param x y (S.localState i (ordinary p P z))) i =
      load (L.label i) ((L.left.ports i).map (bits a x)) ((L.right.ports i).map (bits b y))
        (symbols (L.args p P z i)) := by
  rw [load_symbols]
  exact L.run i x y (S.localState i (ordinary p P z))
    (p.joinA (p.first (seam p P z) (links p P z)) (.inr i)) (p.joinB (p.second (links p P z)) i)

abbrev script : Script (S.backdrop.emitted p P) (Signal M r t) where
  left := (L.left.lift (V ⊕ V)).lift (Layout.Grid M V)
  right := (L.right.lift (V ⊕ V)).lift (Layout.Grid M V)
  tag := L.tagAt p P
  program := L.program P
  reads := L.operands
  incident := L.incident p P
  run := by
    rintro ((i|v|v)|(⟨v, j⟩|⟨v, j⟩)) x y z
    · have he : (S.backdrop.emitted p P).station (.inl (.inl i)) x y z =
          p.insertion (links p P z) (S.param x y (S.localState i (ordinary p P z))) i := by
        simp [Sharing.checks]
        rfl
      rw [he, L.insert_eq]
      exact congrArg (load (L.label i) _ _) (L.operands_item p P z i).symm
    · have he : (S.backdrop.emitted p P).station (.inl (.inr (.inl v))) x y z =
          if S.checks (.inr (.inl v)) (ordinary p P z) then 1 else 0 := by
        simp
        rfl
      rw [he]
      change _ = checkPairs [] [] (((hubReads S v).map Sum.inl).map (L.value p P z))
      rw [List.map_map]
      exact (hub_eval S v L.keyTag (ordinary p P z) [] []).symm
    · change (S.backdrop.emitted p P).station (.inl (.inr (.inr v))) x y z = 1
      simp [Sharing.checks]
    · change p.form P (seam p P z) (links p P z) (.inl (v, j)) =
        chamber Signal.first ((firstList C v).map (firstPoint C P)) [] []
          (((firstList C v).map (first j)).map (L.value p P z))
      rw [List.map_map, chamber_eval]
      simp only [Profile.form]
      congr 1
      funext h
      cases h <;> rfl
    · change p.form P (seam p P z) (links p P z) (.inr (v, j)) =
        chamber Signal.second ((secondList C v).map (secondPoint C)) [] []
          (((secondList C v).map (fun i => back i j)).map (L.value p P z))
      rw [List.map_map, chamber_eval]
      rfl

end Unification.OmegaNetworks.Compression.Sphere.Order.Rules
end

/-!
# One physical dictionary for all emitted configurations

The operations use the input book, the two families of marked sphere
forms, and equality. The decoders depend only on the supplied ordinary
alphabet or one chunk energy, and on the unpadded width.
-/

noncomputable section
namespace Unification.OmegaNetworks.Compression.Sphere.Order
open Finset Classical Surface.Stage Unification.OmegaNetworks.Compression.Sphere.Layout Unification.OmegaNetworks.Compression.Sphere.Surface.Stage.Layout

variable {F : Type} [Field F] [Fintype F] {M r t : ℕ}

def operations (book : Finset (Label F (M * r) (M * t))) (k : ℕ) :
    Finset (Program F (Signal M r t)) :=
  (book.image load) ∪ {checkPairs, fun _ _ _ => 1} ∪
    ((strings univ k).image (chamber Signal.first)) ∪
      ((strings univ k).image (chamber Signal.second))

def frontDecode (M r t e : ℕ) : Decoder (Signal M r t) :=
  decode _ _ (binaryCode _ _ (Chunk.card_le r e)) (Rules.frontTag e)

def backDecode (M r t e : ℕ) : Decoder (Signal M r t) :=
  decode _ _ (binaryCode _ _ (Chunk.card_le t e)) (Rules.backTag e)

def signals (r : ℕ) (codes : Finset (Decoder (Symbol (M * t)))) (N : ℕ) :
    Finset (Decoder (Signal M r t)) :=
  (codes.image (Decoder.map Signal.key)) ∪ ((range (N + 1)).image (frontDecode M r t)) ∪
    ((range (N + 1)).image (backDecode M r t))

def paddedSignals (r : ℕ) (codes : Finset (Decoder (Symbol (M * t)))) (N u : ℕ) :=
  ((range (N + 1)) ×ˢ signals r codes N).image fun i => Decoder.pad u i.1 i.2

def dictionary (book : Finset (Label F (M * r) (M * t))) (codes : Finset (Decoder (Symbol (M * t))))
    (k N u : ℕ) : Finset (Table F) :=
  menu (operations book k) (paddedSignals r codes N u) k N

theorem count_operations (book : Finset (Label F (M * r) (M * t))) (k : ℕ) :
    (operations book k).card ≤ book.card + 2 + 2 * (Fintype.card F + 1) ^ k := by
  unfold operations
  have hh := card_strings (univ : Finset F) k
  simp only [card_univ] at hh
  rw [two_mul, ← add_assoc]
  refine (card_union_le _ _).trans (Nat.add_le_add ?_ (card_image_le.trans hh))
  refine (card_union_le _ _).trans (Nat.add_le_add ?_ (card_image_le.trans hh))
  refine (card_union_le _ _).trans (Nat.add_le_add card_image_le ?_)
  exact (card_insert_le _ _).trans_eq (by rw [card_singleton])

theorem count_signals (r : ℕ) (codes : Finset (Decoder (Symbol (M * t)))) (N u : ℕ) :
    (paddedSignals r codes N u).card ≤ (N + 1) * (codes.card + 2 * (N + 1)) := by
  refine card_image_le.trans ?_
  rw [card_product, card_range]
  apply Nat.mul_le_mul_left
  unfold signals
  rw [two_mul, ← add_assoc]
  refine (card_union_le _ _).trans (Nat.add_le_add ?_ (card_image_le.trans_eq (card_range _)))
  exact (card_union_le _ _).trans (Nat.add_le_add card_image_le (card_image_le.trans_eq (card_range _)))

private theorem polynomial (B N k A S H : ℕ) (hB : 4 ≤ B)
    (hN : N + 2 ≤ B) (hA : A ≤ B) (hS : S ≤ B) (hH : H + 1 ≤ B) :
    ((N + 1) * (N + 2) ^ k) ^ 2 * (A + 2 + 2 * (H + 1) ^ k) * ((2 * k * ((N + 1) * (S + 2 * (N + 1))) + 1) ^ k) ^ 2 ≤
      B ^ ((k + 12) ^ 3) := by
  have hb : 0 < B := by omega
  have he : 1 ≤ B ^ k := Nat.one_le_pow _ _ hb
  have hk : k ≤ B ^ k := Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_left (by omega) _)
  have h₁ : (N + 1) * (N + 2) ^ k ≤ B ^ (k + 1) := by rw [pow_succ']; gcongr; omega
  have h₂ : A + 2 + 2 * (H + 1) ^ k ≤ B ^ (k + 2) := by
    have := Nat.pow_le_pow_left hH k
    rw [pow_add]
    nlinarith [Nat.mul_le_mul_left (B ^ k) (show 4 * B ≤ B ^ 2 by nlinarith)]
  have h₃ : (N + 1) * (S + 2 * (N + 1)) ≤ B ^ 3 := calc
    _ ≤ B * (B + 2 * B) := by gcongr <;> omega
    _ ≤ B ^ 3 := by nlinarith [Nat.mul_le_mul_right (B ^ 2) hB]
  have h₄ : 2 * k * ((N + 1) * (S + 2 * (N + 1))) + 1 ≤ B ^ (k + 4) := calc
    _ ≤ 2 * B ^ k * B ^ 3 + 1 := by gcongr
    _ ≤ B ^ (k + 4) := by
      rw [pow_add]
      nlinarith [Nat.mul_le_mul_right (B ^ k * B ^ 3) hB, Nat.one_le_pow 3 B hb]
  calc
    _ ≤ (B ^ (k + 1)) ^ 2 * B ^ (k + 2) * ((B ^ (k + 4)) ^ k) ^ 2 := by gcongr
    _ = B ^ ((k + 1) * 2 + (k + 2) + (k + 4) * (k * 2)) := by rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]
    _ ≤ _ := Nat.pow_le_pow_right hb (by nlinarith [Nat.zero_le (k ^ 3)])

theorem dictionary_count (book : Finset (Label F (M * r) (M * t)))
    (codes : Finset (Decoder (Symbol (M * t)))) (k N u : ℕ) :
    (dictionary book codes k N u).card ≤
      (N + 2 + Fintype.card F + book.card + codes.card) ^ ((k + 12) ^ 3) := by
  have hf : 1 < Fintype.card F := Fintype.one_lt_card
  refine (menu_count _ _ _ _).trans (le_trans ?_ (polynomial _ N k book.card codes.card
    (Fintype.card F) (by omega) (by omega) (by omega) (by omega) (by omega)))
  gcongr
  · exact count_operations _ _
  · exact count_signals _ _ _ _

end Unification.OmegaNetworks.Compression.Sphere.Order
end

/-! # Ordered tables preserve all host, placement and charge information -/

noncomputable section
namespace Unification.OmegaNetworks.Compression.Sphere.Layout.Fanout
open Unification.OmegaNetworks.Compression.Sphere.Order Finset Classical Packing Rounds

variable {F V α : Type} [Field F] [Fintype V] {a b : Wire} {d h u : ℕ}
  {G : Bundled F a b} {T : Trie V d} (H : Fanout G T (Cell h))
  (he : H.exterior) (hw : ∀ e, u ∣ G.width e) (D : Drawing H.route.net)

private abbrev drawnFreeze : Freeze D.diagram where
  frozen v := T.fixed (H.place v).1
  exterior i := by rw [D.exterior]; cases i with
    | inl i => exact he.1 i
    | inr i => exact he.2 i
  separate i := by rw [D.source, D.target]; exact T.separate (H.edges i.1).2

private abbrev drawnFrame : (drawnFreeze H he D).Frame (Node V d) h where
  place := H.place
  frozen := T.fixed
  keep _ := Iff.rfl
  N := T.adj
  C := T.core
  ns _ _ := T.adj_symm
  cs _ _ := T.core_symm
  sub _ := filter_subset _ _
  group i := by rw [D.source, D.target]; exact (H.edges i.1).1
  edge i := mem_filter.mpr ⟨by rw [D.source, D.target]; exact (H.edges i.val.1).2, i.property⟩
  full i := by rw [D.source, D.target]; exact (H.edges i.1).2

abbrev drawn : LocalTerm F a b h u where
  V := Node V d
  diagram := D.diagram
  freeze := drawnFreeze H he D
  frame := drawnFrame H he D
  one := H.injective
  width v w := by
    have h := H.route.net.divisible v w u (fun e _ _ => hw e.1)
    convert h using 1
    refine @Fintype.card_congr _ _ ?_ ?_ ?_
    exact Equiv.subtypeEquivRight fun i => by rw [D.source, D.target]; rfl
  charge := (H.term he hw).charge
  cover v := by rw [D.arity]; exact le_add_of_nonneg_right (by positivity)
  floor := (H.term he hw).floor

theorem drawn_concentrated {n c K A R g ℓ : ℕ} {W : ℝ} (P : Input F a b h n A R g W)
    (hP : Concentrated P (H.term he hw) K c ℓ) : Concentrated P (H.drawn he hw D) K c ℓ :=
  ⟨hP.cells, hP.coreDegree, hP.fullDegree, hP.frozenCount, hP.frozenMax, hP.frozenSquare,
    hP.coreMax, hP.coreSum⟩

abbrev routed (s : Script G α) (u : ℕ) := (s.pad u).route (H.pad u).route

abbrev ordered (hu : 0 < u) (s : Script G α) : LocalTerm F a b h u :=
  (H.pad u).drawn he (G.divisible_pad u hu) (H.routed s u).drawing

theorem eval_ordered (hu : 0 < u) (s : Script G α) : (H.ordered he hu s).diagram.eval = G.eval :=
  (H.routed s u).eval.trans ((H.pad u).route.eval_net.trans (G.eval_pad u))

end Unification.OmegaNetworks.Compression.Sphere.Layout.Fanout
end

/-! # Numerical hypotheses for emitting a terminal configuration -/

noncomputable section
namespace Unification.OmegaNetworks.Compression.Sphere.Layout.Sharing.Geo.Raw
open Classical Finset Rounds
open Unification.OmegaNetworks.Compression.Rounds.SphereScale (Scales size budget q)

variable {F U X E V K : Type} [Field F] [Fintype E] [Fintype V] [Fintype K] {M r t : ℕ}
  {C : V → Surface.Cell F (M * r) (M * t) U E X} {a b : Wire} {Y : Alphabet K}
  {S : Sharing C a b Y} {h D T R g k ℓ L B m : ℕ} {W : ℝ} {P : Input F a b h D T R g W}
  {G : S.Geo P k} {e : E → ℕ} {thin : Place C → Prop} {selector : K → Prop}
  (hr : G.Raw ℓ L B m e thin selector) (s : Scales g ℓ D T L B m)
  (ha : M * r = m * B) (hb : M * t = m) (hM : M = SphereScale.chunks ℓ D)
  (hk : allocation g ℓ ≤ k)

include s hk in
theorem slots_fit : SphereScale.probes ℓ D + D ^ 5 ≤ D ^ k ∧
    SphereScale.chunks ℓ D ≤ D ^ k ∧ g ≤ D ^ k := by
  have h := s.bound
  have hpos := s.Dpos
  have he : 8 * (ℓ + 32) + 10 ≤ k :=
    (Nat.add_le_add_right (Nat.le_add_left _ _) 10).trans hk
  have hx : 1600 * D ≤ D ^ 2 := by nlinarith
  have hn : SphereScale.probes ℓ D ≤ D ^ (2 + (ℓ + 32) * 8) := by
    rw [SphereScale.probes, size, q, pow_add D 2, pow_mul]
    exact Nat.mul_le_mul_right _ hx
  refine ⟨?_, ?_, ?_⟩
  · calc
      _ ≤ 2 * D ^ (2 + (ℓ + 32) * 8) := by
        rw [two_mul]
        exact Nat.add_le_add hn (Nat.pow_le_pow_right hpos (by omega))
      _ ≤ D ^ (2 + (ℓ + 32) * 8 + 1) := by rw [pow_succ']; gcongr; omega
      _ ≤ _ := Nat.pow_le_pow_right hpos (by omega)
  · rw [SphereScale.chunks, q, ← pow_mul]
    exact Nat.pow_le_pow_right hpos (by omega)
  · exact (show g ≤ D by have := s.degree; omega).trans (Nat.le_self_pow (by omega) _)

include hr s hM in
omit [Field F] [Fintype K] in
theorem term_count (hroom : ∀ v, (C v).stations.length ≤ SphereScale.room ℓ D g) :
    Fintype.card (Profile C e) ≤ (SphereScale.depth ℓ D g L (m * B) + 1) ^
      (SphereScale.chunks ℓ D * (Fintype.card E + 2 * SphereScale.room ℓ D g * Fintype.card V)) := by
  let N := SphereScale.depth ℓ D g L (m * B)
  have he (i : E) : e i ≤ N := (hr.seamEnergy i).trans (by
    unfold N SphereScale.depth
    exact Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ s.pos))
  have h₁ (i : Place C) : (item C i).a ≤ N :=
    ((Nat.le_mul_of_pos_left _ s.pos).trans (Nat.le_add_right _ _)).trans (hr.energy i)
  have h₂ (i : Place C) : (item C i).b ≤ N := (Nat.le_add_left _ _).trans (hr.energy i)
  refine (card_profile C e N he h₁ h₂).trans (Nat.pow_le_pow_right (Nat.zero_lt_succ _) ?_)
  have hc : Fintype.card (Place C) ≤ SphereScale.room ℓ D g * Fintype.card V := by
    rw [Fintype.card_sigma, mul_comm (SphereScale.room ℓ D g)]
    simpa using sum_le_card_nsmul univ (fun v => (C v).stations.length) _ (fun v _ => hroom v)
  rw [← hM, mul_assoc]
  gcongr

include hr s ha hb hM hk

theorem budgets (d : ℕ) : G.Budgets d ℓ e := by
  have hW : 0 ≤ W := le_trans (by positivity) hr.occupied
  have hD := s.Dpos
  have hbig : 122 * budget g ≤ k ∧ 17 * (budget g) ^ 2 ≤ k ∧ 14 ≤ k := by
    unfold allocation at hk
    refine ⟨?_, ?_, ?_⟩ <;> nlinarith only [hk]
  have hk' : budget g ≤ k := by omega
  refine ⟨?_, ?_, ?_, hr.ordinary_small s, ?_, ?_, ?_, ?_, hr.chamber_load s ha hb hM, ?_⟩
  · refine le_trans ?_ hr.occupied
    gcongr
    exact le_mul_of_one_le_right (by positivity) (by exact_mod_cast hD)
  · exact fun v => (hr.keys v).trans (Nat.pow_le_pow_right s.Dpos hbig.2.2)
  · exact fun v => ((hr.seams v).trans (show budget g ≤ D by have := s.large; omega)).trans
      (Nat.le_self_pow (by omega) _)
  · exact hr.collectors.trans (by gcongr)
  · intro i hi
    have hx : (S.exteriorLoad i : ℝ) ≤ budget g * (D : ℝ) * T := by exact_mod_cast hr.exterior i hi
    calc
      _ ≤ 11 * (budget g : ℝ) * D * T := by unfold stationLoad; linarith only [hx, hr.leg_le s ha hb hM i]
      _ ≤ _ := by gcongr; exact_mod_cast (show 11 * budget g ≤ k by omega)
  · refine (hr.frozen_square s ha hb hM).trans ?_
    gcongr
    exact_mod_cast hbig.1
  · exact fun i hi => (hr.residue_le s ha hb hM i hi).trans (room hD (by decide))
  · refine (hr.total_load s ha hb hM).trans ?_
    calc
      _ ≤ (k : ℝ) * W := by gcongr; exact_mod_cast hbig.2.1
      _ ≤ _ := le_mul_of_one_le_right (by positivity) (by simp)

end Unification.OmegaNetworks.Compression.Sphere.Layout.Sharing.Geo.Raw
end

/-! # The dictionary and port-order bounds survive routing and padding -/

noncomputable section
namespace Unification.OmegaNetworks.Compression.Sphere.Layout.Fanout
open Unification.OmegaNetworks.Compression.Sphere.Order Packing Rounds Classical Finset

variable {F V α : Type} [Field F] [Fintype V] {a b : Wire} {d h u : ℕ}
  {G : Bundled F a b} {T : Trie V d} (H : Fanout G T (Cell h))
  (he : H.exterior) (hu : 0 < u)

omit [Fintype V] [Field F] in
theorem source_arity (G : Bundled F a b) (e : G.E) : G.width e ≤ G.arity (G.src e) := by
  have h := single_le_sum (f := fun j => if G.src j = G.src e then G.width j else 0)
    (fun _ (_ : _ ∈ univ) => Nat.zero_le _) (mem_univ e)
  rw [ite_eq_left rfl] at h
  unfold Bundled.arity
  omega

variable {D W₀ R g C z ℓ : ℕ} {W : ℝ} {P : Input F a b h D W₀ R g W}
  (hc : Concentrated P (H.finish he hu) C z ℓ) (hD : 1 ≤ D) (hC : 1 ≤ C)

include hc hD hC in
theorem arity_max (v : Node G.V d) : (H.pad u).route.net.arity v ≤ C * D * W₀ := by
  have hl : ((H.pad u).route.net.arity v : ℝ) ≤ (H.finish he hu).charge v :=
    le_add_of_nonneg_right (by positivity)
  apply (Nat.cast_le (α := ℝ)).mp
  push_cast
  refine hl.trans ?_
  by_cases hv : (H.finish he hu).freeze.frozen v
  · exact hc.frozenMax ⟨v, hv⟩
  · calc
      _ ≤ (H.finish he hu).charge v * (D : ℝ) ^ ℓ := le_mul_of_one_le_right
        ((Nat.cast_nonneg _).trans hl) (one_le_pow₀ (by exact_mod_cast hD))
      _ ≤ W₀ := hc.coreMax ⟨v, hv⟩
      _ ≤ _ := le_mul_of_one_le_left (by positivity) (by exact_mod_cast Nat.mul_pos hC hD)

include hc hD hC in
theorem ordered_properties (s : Script G α) (k N K : ℕ)
    (ops : Finset (Program F α)) (signals : Finset (Decoder α))
    (h₀ : checkPairs ∈ ops) (hop : ∀ v, s.program v ∈ ops)
    (hs : ∀ e, s.signal e ∈ signals) (hr : ∀ v, (s.reads v).length ≤ k)
    (hk : ∀ v, G.degree v ≤ K) (hR : 4 * K ≤ k) (hN : C * D * W₀ ≤ N) :
    Concentrated P (H.ordered he hu s) C z ℓ ∧
      (H.ordered he hu s).diagram.PortOrder (k + 2) ∧
      ∀ v, (H.ordered he hu s).diagram.table v ∈ menu ops
        (((range (N + 1)) ×ˢ signals).image fun i => Decoder.pad u i.1 i.2) k N := by
  let q := H.routed s u
  have ha (v) := (H.arity_max he hu hc hD hC v).trans hN
  have hd (v) : (H.pad u).route.net.degree v ≤ 2 * K := (H.pad u).fan_degree hk v
  have hdeg (v) : (H.pad u).route.net.degree v ≤ k := (hd v).trans (by omega)
  refine ⟨(H.pad u).drawn_concentrated he _ _ P hc, q.drawing.order (fun v => Nat.add_le_add_right (hdeg v) 2), ?_⟩
  apply q.menu_mem _ _ _ _ _ _ ha hdeg
  · rintro (v|v)
    · simpa [q] using hr v
    · exact ((s.pad u).length_route (H.pad u).route v).trans (by have := hd (.inr v); omega)
  · rintro (v|v)
    · exact hop v
    · exact h₀
  · intro e
    have hh : G.width e.1 ≤ N := calc
      _ ≤ (G.pad u).width e.1 := Diagram.le_padWidth _ _
      _ ≤ (G.pad u).arity (G.src e.1) := source_arity (G.pad u) _
      _ = (H.pad u).route.net.arity (.inl (G.src e.1)) := (Routes.old_arity _ _).symm
      _ ≤ N := ha _
    exact mem_image.mpr ⟨(G.width e.1, s.signal e.1), mem_product.mpr ⟨mem_range.mpr (by omega), hs e.1⟩,
      (s.signal_pad u e.1).symm⟩

end Unification.OmegaNetworks.Compression.Sphere.Layout.Fanout
end

/-! # Initial energy estimates at the chosen public and private scales -/

noncomputable section
namespace Unification.OmegaNetworks.Compression.Rounds.SphereScale.Scales
open Routing.Private

variable {g ℓ D T m b d : ℕ} (s : Scales g ℓ D T m b d)
private theorem constants (c : ℕ) :
    200 + 1600 * (c + 1) ≤ 2000 * (c + 1) ∧ 2000 * (c + 1) + 16 ≤ 10000000 * (c + 1) := by
  constructor <;> omega

include s

private theorem block_le : b ≤ m * size ℓ D := by
  rw [s.block]
  exact Nat.mul_le_mul_left m (Nat.pow_le_pow_right s.qpos (by decide))

theorem reserve_bound :
    Input.reserve D b d (probes ℓ D) m (energy ℓ D (d * b)) ≤
      2000 * (energyConstant + 1) * D * m * energy ℓ D (d * b) := by
  let R := d * b
  let A := size ℓ D
  let H := R * A ^ 2
  have h₁ : m * R ≤ m * R * A := Nat.le_mul_of_pos_right _ s.apos
  have h₂ : d * (energyConstant * b ^ 2) ≤ energyConstant * m * R * A := calc
    _ = (energyConstant * R) * b := by unfold R; ring
    _ ≤ (energyConstant * R) * (m * A) := Nat.mul_le_mul_left _ s.block_le
    _ = _ := by ring
  unfold Input.reserve probes
  change 2 * m * H * (100 * D) + 1600 * D * A * (m * R + d * (energyConstant * b ^ 2)) ≤ _
  calc
    _ ≤ 2 * m * H * (100 * D) + 1600 * D * A * (m * R * A + energyConstant * m * R * A) :=
      Nat.add_le_add_left (Nat.mul_le_mul_left _ (Nat.add_le_add h₁ h₂)) _
    _ = (200 + 1600 * (energyConstant + 1)) * (D * m * H) := by unfold H; ring
    _ ≤ (2000 * (energyConstant + 1)) * (D * m * H) := Nat.mul_le_mul_right (D * m * H)
      (constants energyConstant).1
    _ = _ := by change _ = 2000 * (energyConstant + 1) * D * m * H; ring

private theorem square_upper :
    (T : ℝ) ^ 2 ≤ 4 * (d * b : ℕ) * energy ℓ D (d * b) := by
  have ht : T ^ 2 ≤ 4 * (d * b) * energy ℓ D (d * b) := calc
    _ ≤ (2 * (d * b * size ℓ D)) ^ 2 := Nat.pow_le_pow_left s.upper _
    _ = _ := by unfold energy; ring
  exact_mod_cast ht

theorem initial_bound :
    (1 + 4 * g : ℕ) * Input.initialEnergy D T b d (probes ℓ D) m (energy ℓ D (d * b)) ≤
      (budget g * D ^ 2 * m * energy ℓ D (d * b) : ℕ) := by
  let H := energy ℓ D (d * b)
  have ht : 8 * (200 * (D : ℝ) * T) ^ 2 / (d * b : ℕ) ≤ (1280000 * D ^ 2 * H : ℕ) := by
    apply (div_le_iff₀ (Nat.cast_pos.mpr s.Rpos)).mpr
    calc
      _ = (320000 * (D : ℝ) ^ 2) * T ^ 2 := by ring
      _ ≤ (320000 * (D : ℝ) ^ 2) * (4 * (d * b : ℕ) * H) :=
        mul_le_mul_of_nonneg_left s.square_upper (by positivity)
      _ = _ := by push_cast; ring
  let A := 2000 * (energyConstant + 1)
  have r : Input.reserve D b d (probes ℓ D) m H ≤ A * D ^ 2 * m * H :=
    s.reserve_bound.trans (by gcongr; exact Nat.le_self_pow (by decide) _)
  have hx : Input.initialEnergy D T b d (probes ℓ D) m H ≤
      (A * D ^ 2 * m * H + m * (1280000 * D ^ 2 * H) : ℕ) := by
    rw [Input.initialEnergy, Nat.cast_add, Nat.cast_mul m]
    exact add_le_add (Nat.cast_le.mpr r) (mul_le_mul_of_nonneg_left ht (Nat.cast_nonneg _))
  apply (mul_le_mul_of_nonneg_left hx (Nat.cast_nonneg _)).trans
  rw [← Nat.cast_mul, Nat.cast_le]
  change _ ≤ budget g * D ^ 2 * m * H
  calc
    _ = (A + 1280000) * ((1 + 4 * g) * D ^ 2 * m * H) := by ring
    _ ≤ (10000000 * (energyConstant + 1)) * ((1 + 4 * g) * D ^ 2 * m * H) :=
      Nat.mul_le_mul_right _ (by unfold A; omega)
    _ = _ := by unfold budget; ring

theorem global_bound (N : ℕ) (W : ℝ) (hN : (N : ℝ) * D * T ≤ W) :
    (1 + 4 * g : ℕ) * (N * (Input.reserve D b d (probes ℓ D) m (energy ℓ D (d * b)) : ℝ) +
      m * (8 * W * T / (d * b : ℕ))) ≤ budget g * (m : ℝ) * size ℓ D * W := by
  have hw : 0 ≤ W := le_trans (by positivity) hN
  let A := size ℓ D
  let Q := 2000 * (energyConstant + 1)
  have hr : Input.reserve D b d (probes ℓ D) m (energy ℓ D (d * b)) ≤ Q * D * m * (T * A) :=
    s.reserve_bound.trans (Nat.mul_le_mul_left _ s.smallH)
  have hx : N * (Input.reserve D b d (probes ℓ D) m (energy ℓ D (d * b)) : ℝ) ≤ (Q : ℝ) * m * A * W := calc
    _ ≤ (N : ℝ) * (Q * D * m * (T * A) : ℕ) := mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hr) (Nat.cast_nonneg _)
    _ = (Q : ℝ) * m * A * (N * D * T) := by push_cast; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hN (by positivity)
  have ht : 8 * W * T / (d * b : ℕ) ≤ 16 * W * A := by
    apply (div_le_iff₀ (Nat.cast_pos.mpr s.Rpos)).mpr
    calc
      _ ≤ 8 * W * (2 * (d * b * A) : ℕ) := mul_le_mul_of_nonneg_left (Nat.cast_le.mpr s.upper) (by positivity)
      _ = _ := by push_cast; ring
  apply (mul_le_mul_of_nonneg_left (add_le_add hx (mul_le_mul_of_nonneg_left ht (Nat.cast_nonneg m)))
    (Nat.cast_nonneg _)).trans
  have h : (1 + 4 * g) * (Q + 16) ≤ budget g := by
    rw [budget, mul_comm 10000000, mul_assoc]
    exact Nat.mul_le_mul_left (1 + 4 * g) (constants energyConstant).2
  calc
    _ = ((1 + 4 * g) * (Q + 16) : ℕ) * ((m : ℝ) * A * W) := by push_cast; ring
    _ ≤ (budget g : ℝ) * ((m : ℝ) * A * W) := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr h) (by positivity)
    _ = _ := by unfold A; ring

end Unification.OmegaNetworks.Compression.Rounds.SphereScale.Scales
end

section
/-! # Polynomial bounds for cell slots and ordinary key counts -/

namespace Unification.OmegaNetworks.Compression.Rounds.SphereScale

open Sphere.Layout.Sharing
variable {g ℓ D T m b d : ℕ} (s : Scales g ℓ D T m b d)
include s

theorem Scales.budget_le : budget g ≤ D := by have := s.large; omega

theorem Scales.hits_le : budget g * D ^ 2 ≤ D ^ 3 := calc
  _ ≤ D * D ^ 2 := Nat.mul_le_mul_right _ s.budget_le
  _ = _ := by ring

theorem Scales.room_le : room ℓ D g ≤ D ^ allocation g ℓ := by
  let a := size ℓ D
  have ha : 1 ≤ a := s.apos
  have hD := s.bound
  have hl : 100 * D + 2 * g + 1 ≤ 200 * D := by have := s.degree; omega
  have hD' : 1800 * D ≤ D ^ 2 := by nlinarith
  calc
    _ = (100 * D + 2 * g + 1) + 1600 * D * a + budget g * D ^ 2 := by unfold room slots probes a; ring
    _ ≤ 200 * D * a + 1600 * D * a + D ^ 3 * a := Nat.add_le_add
      (Nat.add_le_add_right (hl.trans (Nat.le_mul_of_pos_right _ ha)) _)
      (s.hits_le.trans (Nat.le_mul_of_pos_right _ ha))
    _ = (1800 * D + D ^ 3) * a := by ring
    _ ≤ D ^ 4 * a := by
      apply Nat.mul_le_mul_right
      have h₂ := hD'.trans (Nat.pow_le_pow_right s.Dpos (by decide : 2 ≤ 3))
      have h₃ := Nat.mul_le_mul_right (D ^ 3) (by omega : 2 ≤ D)
      rw [show D * D ^ 3 = D ^ 4 by ring] at h₃
      omega
    _ = D ^ (4 + (ℓ + 32) * 8) := by unfold a size q; rw [pow_add D 4, pow_mul]
    _ ≤ _ := Nat.pow_le_pow_right s.Dpos (by unfold allocation; omega)

theorem Scales.chunks_le : chunks ℓ D ≤ D ^ allocation g ℓ := by
  unfold chunks q
  rw [← pow_mul]
  exact Nat.pow_le_pow_right s.Dpos (by unfold allocation; omega)

theorem Scales.footprint_le :
    budget g * D ^ 2 * Sphere.Surface.Stage.loadLimit (D ^ 5) (budget g * D ^ 2) + 1 ≤ D ^ 14 := by
  have hd := s.bound
  have h₁ := Nat.le_self_pow (by decide : 5 ≠ 0) D
  have h₂ := Nat.le_self_pow (by decide : 3 ≠ 0) D
  have h₃ := Nat.le_self_pow (by decide : 8 ≠ 0) D
  have hp := s.hits_le
  unfold Sphere.Surface.Stage.loadLimit
  calc
    _ ≤ D ^ 3 * ((2 * D ^ 5) * (2 * D ^ 3) + 1) + 1 := by gcongr <;> omega
    _ = 4 * D ^ 11 + D ^ 3 + 1 := by ring
    _ ≤ 6 * D ^ 11 := by have := Nat.pow_le_pow_right s.Dpos (by decide : 3 ≤ 11); omega
    _ ≤ D ^ 3 * D ^ 11 := Nat.mul_le_mul_right _ (by omega)
    _ = _ := by ring

end Unification.OmegaNetworks.Compression.Rounds.SphereScale
end

/-! # Energy, space, and visitation bounds throughout a motion -/

noncomputable section
namespace Unification.OmegaNetworks.Compression.Rounds.Input
open Sphere Surface Finset Routing.Private
open Unification.OmegaNetworks.Compression.Rounds.SphereScale (Scales size budget probes room depth)
open scoped Classical

variable {F K : Type} {x y : Wire} {h D T b d g ℓ m U : ℕ} {W ε : ℝ}
  (P : Input F x y h D T (d * b) g W)
  [Field F] [Field K] [Algebra K F] (p : P.Kits K m (probes ℓ D) ε)
  (s : P.Occupied → Shape (probes ℓ D) b d)

local notation "H" => SphereScale.energy ℓ D (d * b)
local notation "N" => depth ℓ D g m (d * b)

variable (sc : Scales g ℓ D T m b d)
  {z : Stage F (d * b) d P.diagram.V P.Occupied P.grid.Seam (P.Parameters p)}
  (reach : (P.plant p s).Reach m (2 * g) (SphereScale.energy ℓ D (d * b)) U z)

include sc

private theorem initial_local (c : P.Occupied) :
    let a := (P.plant p s).ledger m H
    (1 + 2 * (2 * g)) * (a.mobile c + a.collected c + ∑ e ∈ (P.plant p s).edges c, a.seam e) ≤ N := by
  rw [show 2 * (2 * g) = 4 * g by omega]
  apply (Nat.cast_le (α := ℝ)).mp
  rw [Nat.cast_mul]
  exact (mul_le_mul_of_nonneg_left (P.plant_local_energy p s sc.Rpos H c)
    (Nat.cast_nonneg _)).trans sc.initial_bound

private theorem initial_seam_bound (c : P.Occupied) :
    (∑ e ∈ (P.plant p s).edges c, ((P.plant p s).ledger m H).seam e) ≤ N :=
  (Nat.le_add_left _ _).trans ((Nat.le_mul_of_pos_left _ (by omega)).trans
    (P.initial_local p s sc c))

include reach

theorem moved_room : z.Room (room ℓ D g) N := by
  refine P.plant_room p s sc.Rpos sc.pos sc.Hpos _ _ ?_ sc.initial_bound reach
  let e := initialEnergy D T b d (probes ℓ D) m H
  have h₀ : 0 ≤ e := by unfold e initialEnergy; positivity
  have he : e ≤ (N : ℝ) := (le_mul_of_one_le_left h₀ (by norm_cast; omega)).trans sc.initial_bound
  have h₁ : 2 * m * H * (100 * D + probes ℓ D + 1 + 2 * g) + N ≤ 2 * m * H * room ℓ D g := by
    conv_rhs => rw [room, SphereScale.slots, mul_add]
    rw [show 100 * D + 2 * g + probes ℓ D + 1 = 100 * D + probes ℓ D + 1 + 2 * g by omega]
    apply Nat.add_le_add_left
    change budget g * D ^ 2 * m * H ≤ _
    rw [show 2 * m * H * (budget g * D ^ 2) = 2 * (budget g * D ^ 2 * m * H) by ring]
    omega
  exact (add_le_add_right he _).trans (by exact_mod_cast h₁)

theorem moved_visits (c : P.Occupied) : z.visits c ≤ budget g * D ^ 2 := by
  have ht := (reach.budget.limits (fun _ => rfl) (P.plant_zero p s H) rfl).2.2.1 c
  have hb := ht.trans (P.initial_seam_bound p s sc c)
  have hv : 2 * m * H * z.visits c ≤ N := by
    unfold Stage.visits
    rw [reach.edges_eq]
    exact hb
  have pos : 0 < m * H := Nat.mul_pos sc.pos sc.Hpos
  apply Nat.le_of_mul_le_mul_left _ pos
  exact ((Nat.mul_le_mul_right _ (show m * H ≤ 2 * m * H by rw [mul_assoc]; omega)).trans hv).trans_eq
    (by unfold depth; ring)

theorem moved_seam (e : P.grid.Seam) : z.scene.level e ≤ budget g * D ^ 2 * H := by
  let c := e.val.1
  have he : e ∈ (P.plant p s).edges c := by
    rw [P.plant_edges]
    simp [Grid.ports, c]
  have hi : ((P.plant p s).ledger m H).seam e ≤ N :=
    (single_le_sum (fun _ _ => Nat.zero_le _) he).trans (P.initial_seam_bound p s sc c)
  have ht := reach.budget.edge e
  change m * z.scene.level e + _ ≤ ((P.plant p s).ledger m H).seam e + 2 * m * H * 0 at ht
  rw [mul_zero, add_zero] at ht
  apply Nat.le_of_mul_le_mul_left _ sc.pos
  exact ((Nat.le_add_right _ _).trans (ht.trans hi)).trans_eq (by unfold depth; ring)

omit reach sc in
private theorem item_sum (v : P.Occupied) :
    (∑ i : Fin (z.scene.cell v).stations.length, energyOf m (Layout.item z.scene.cell ⟨v, i⟩)) ≤
      (z.ledger m H).mobile v + (z.ledger m H).collected v := by
  refine le_trans ?_ (z.energy_le m H v)
  dsimp only [Layout.item, energyOf]
  rw [sum_add_distrib, ← mul_sum]
  have he (f : z.St → ℕ) : ∑ i, f ((z.scene.cell v).stations.get i) =
      ((z.scene.cell v).stations.map f).sum := by
    rw [← List.sum_ofFn]
    change (List.ofFn (f ∘ (z.scene.cell v).stations.get)).sum = _
    rw [← List.map_ofFn, List.ofFn_get]
  rw [he Station.a, he Station.b]
  exact le_rfl

theorem moved_energy (i : Layout.Place z.scene.cell) :
    energyOf m (Layout.item z.scene.cell i) ≤ N := by
  rcases i with ⟨v, i⟩
  have ht := (reach.budget.limits (fun _ => rfl) (P.plant_zero p s H) rfl).2.1 v
  exact (single_le_sum (fun _ _ => Nat.zero_le _) (mem_univ i)).trans
    ((P.item_sum p (z := z) v).trans (ht.trans (P.initial_local p s sc v)))

theorem moved_total (frozen : Layout.Place z.scene.cell → Prop) :
    (∑ i : {i // frozen i}, (energyOf m (Layout.item z.scene.cell i.val) : ℝ)) ≤
      budget g * (m : ℝ) * size ℓ D * W := by
  let f (i : Layout.Place z.scene.cell) := energyOf m (Layout.item z.scene.cell i)
  have ht := (reach.budget.limits (fun _ => rfl) (P.plant_zero p s H) rfl).1
  have hs : (∑ i : {i // frozen i}, f i.val) ≤ ∑ i, f i := by
    rw [← sum_subtype (univ.filter frozen) (fun _ => mem_filter_univ _) f]
    exact sum_le_sum_of_subset (subset_univ _)
  rw [Fintype.sum_sigma] at hs
  have h₁ := (hs.trans (sum_le_sum fun c _ => P.item_sum p (z := z) c)).trans ht
  have hc : (Fintype.card P.Occupied : ℝ) * D * T ≤ W := by
    rw [show Fintype.card P.Occupied = (univ.image P.place).card from Fintype.card_coe _]
    exact P.occupied
  rw [← Nat.cast_sum]
  apply ((Nat.cast_le (α := ℝ)).mpr h₁).trans
  rw [Nat.cast_mul, show 2 * (2 * g) = 4 * g by omega]
  exact (mul_le_mul_of_nonneg_left (P.plant_global_energy p s sc.Rpos H) (Nat.cast_nonneg _)).trans
    (sc.global_bound _ _ hc)

end Unification.OmegaNetworks.Compression.Rounds.Input
end

/-! # Expansion of one terminal surface into padded bit diagrams -/

noncomputable section
namespace Unification.OmegaNetworks.Compression.Rounds.Input
open Sphere Surface Finset
open scoped Classical

variable {F K : Type} [Field F] [Field K] [Algebra K F] {x y : Wire}
  {h D T b d g m ℓ : ℕ} {W : ℝ} (P : Input F x y h D T (d * b) g W)

abbrev Tools (K : Type) [Field K] [Algebra K F] (ℓ m : ℕ) :=
  P.Kits K m (SphereScale.probes ℓ D) (SphereScale.rate ℓ D)

abbrev Configuration (p : P.Tools K ℓ m) :=
  Stage F (d * b) d P.diagram.V P.Occupied P.grid.Seam ((Val x × Val y) × Template.Keys p)

def termsBound (ℓ m : ℕ) :=
  (SphereScale.depth ℓ D g m (d * b) + 1) ^
    (SphereScale.chunks ℓ D * (Fintype.card P.grid.Seam + 2 * SphereScale.room ℓ D g *
      Fintype.card P.Occupied))

def Emitted (p : P.Tools K ℓ m) (z : P.Configuration p) (u C a : ℕ) : Prop :=
  ∃ (I : Type) (_ : Fintype I) (Q : I → LocalTerm F x y h u) (c : I → F),
    Fintype.card I ≤ P.termsBound ℓ m ∧
    (∀ x y, ∑ i, c i * (Q i).diagram.eval x y = ∑ j, z.value m ((x, y), j)) ∧
    ∀ i, Concentrated P (Q i) C a ℓ

end Unification.OmegaNetworks.Compression.Rounds.Input
end

/-!
# Exterior bits stay at named collectors

The place of each immobile station is unique, including its index
within the cell. Charging exterior bits to the original station then
preserves the initial maximum and square bounds.
-/

noncomputable section
namespace Unification.OmegaNetworks.Compression.Rounds.Input
open Sphere Surface Finset Routing.Private
open Sphere.Layout (Place item)
open scoped Classical

variable {F K : Type} [Field F] [Field K] [Algebra K F] {x y : Wire}
  {h D T b d g m ℓ H U : ℕ} {W : ℝ} (P : Input F x y h D T (d * b) g W)
  (p : P.Tools K ℓ m) (s : P.Occupied → Shape (SphereScale.probes ℓ D) b d)
  {z : P.Configuration p} (hz : (P.plant p s).Reach m (2 * g) H U z)

include hz in
private theorem name_unique {v : P.diagram.V} (i j : Place z.scene.cell)
    (hi : (item z.scene.cell i).label.name = some v)
    (hj : (item z.scene.cell j).label.name = some v) : i = j := by
  obtain ⟨a, i⟩ := i
  obtain ⟨b, j⟩ := j
  have hab : a = b := (P.reached_name p s hz (List.get_mem _ i) hi).2.symm.trans
    (P.reached_name p s hz (List.get_mem _ j) hj).2
  subst b
  have hn := (hz.names (P.plant_controls p s) a).nodup_iff.mpr (P.plant_nodup p s a)
  have hp := List.pairwise_iff_get.mp (List.pairwise_filterMap.mp hn)
  rcases lt_trichotomy i j with he | rfl | he
  · exact (hp i j he _ hi _ hj rfl).elim
  · rfl
  · exact (hp j i he _ hj _ hi rfl).elim

include hz in
private theorem exists_named (q : slots x ⊕ slots y) :
    ∃ i : Place z.scene.cell, (item z.scene.cell i).label.name = some (Packing.portEnd P.diagram q) := by
  obtain ⟨⟨c, a⟩, ⟨hm, he⟩, _⟩ := P.reached_unique p s hz _ (P.ext q)
  change a ∈ (z.scene.cell c).stations at hm
  obtain ⟨j, rfl⟩ := List.get_of_mem hm
  exact ⟨⟨c, j⟩, he⟩

def draw (q : slots x ⊕ slots y) : Place z.scene.cell := (P.exists_named p s hz q).choose

theorem draw_name (q : slots x ⊕ slots y) :
    (item z.scene.cell (P.draw p s hz q)).label.name = some (Packing.portEnd P.diagram q) :=
  (P.exists_named p s hz q).choose_spec

theorem draw_eq (q : slots x ⊕ slots y) (i : Place z.scene.cell)
    (hi : (item z.scene.cell i).label.name = some (Packing.portEnd P.diagram q)) :
    P.draw p s hz q = i :=
  P.name_unique p s hz _ _ (P.draw_name p s hz q) hi

theorem draw_collector (q : slots x ⊕ slots y) :
    (item z.scene.cell (P.draw p s hz q)).label.role = .collector :=
  (hz.controls (P.plant_controls p s) _ _ (List.get_mem ..)).named
    (fun h => by have := (P.draw_name p s hz q).symm.trans h; cases this)

def drawLoad (i : Place z.scene.cell) :=
  Fintype.card {j // P.draw p s hz (.inl j) = i} + Fintype.card {j // P.draw p s hz (.inr j) = i}

private theorem draw_load (i : Place z.scene.cell) : (P.drawLoad p s hz i : ℝ) ≤
    ((item z.scene.cell i).label.name.elim 0 P.diagram.arity : ℕ) := by
  have he q : P.draw p s hz q = i ↔ (item z.scene.cell i).label.name = some (Packing.portEnd P.diagram q) :=
    ⟨fun h => h ▸ P.draw_name p s hz q, P.draw_eq p s hz q i⟩
  cases hn : (item z.scene.cell i).label.name with
  | none => simp [drawLoad, he, hn]
  | some v =>
    have ho : P.drawLoad p s hz i = Packing.exterior P.diagram id v := by
      simp only [drawLoad, Packing.exterior, Fintype.card_subtype, he, hn, Option.some.injEq,
        Packing.portEnd, Sum.elim_inl, Sum.elim_inr, id_eq, eq_comm (a := v)]
    have hw := Packing.site_arity P.diagram id v
    simp only [Packing.push, id_eq, sum_ite_eq', mem_univ, ite_true] at hw
    simpa [ho] using (le_add_of_nonneg_right (Nat.cast_nonneg _)).trans_eq hw.symm

theorem draw_max (i : Place z.scene.cell) : (P.drawLoad p s hz i : ℝ) ≤ 100 * D * T := by
  refine (P.draw_load p s hz i).trans ?_
  cases hn : (item z.scene.cell i).label.name with
  | none => simp; positivity
  | some v =>
    refine le_trans ?_ (P.mass (P.place v))
    unfold Packing.push
    simpa using single_le_sum (s := univ)
      (f := fun w => if P.place w = P.place v then (P.diagram.arity w : ℝ) else 0)
      (fun _ _ => by positivity) (mem_univ v)

theorem draw_squares :
    (∑ i : Place z.scene.cell, (P.drawLoad p s hz i : ℝ) ^ 2) ≤ W * T := by
  calc
    _ ≤ ∑ i : Place z.scene.cell, ∑ v,
        if (item z.scene.cell i).label.name = some v then (P.diagram.arity v : ℝ) ^ 2 else 0 := by
      refine sum_le_sum fun i _ => ?_
      have hd := pow_le_pow_left₀ (Nat.cast_nonneg _) (P.draw_load p s hz i) 2
      cases hn : (item z.scene.cell i).label.name <;> simpa [hn] using hd
    _ ≤ ∑ v, (P.diagram.arity v : ℝ) ^ 2 := by
      rw [sum_comm]
      refine sum_le_sum fun v _ => ?_
      by_cases he : ∃ i, (item z.scene.cell i).label.name = some v
      · obtain ⟨i, hi⟩ := he
        have hq j : (item z.scene.cell j).label.name = some v ↔ j = i :=
          ⟨fun hj => P.name_unique p s hz j i hj hi, fun h => h ▸ hi⟩
        simp only [hq, sum_ite_eq', mem_univ, ite_true, le_refl]
      · push Not at he
        simp [he]
    _ ≤ _ := P.squares

theorem draw_fixed_squares :
    (∑ i : {i : Place z.scene.cell // (item z.scene.cell i).label.role = .collector},
      (P.drawLoad p s hz i.val : ℝ) ^ 2) ≤ W * T := by
  refine le_trans ?_ (P.draw_squares p s hz)
  rw [← sum_subtype (univ.filter fun i => (item z.scene.cell i).label.role = .collector)
    (by simp) (fun i => (P.drawLoad p s hz i : ℝ) ^ 2)]
  exact sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => sq_nonneg _)

end Unification.OmegaNetworks.Compression.Rounds.Input
end

/-! # Unchunked motion bounds for a terminal stage -/

noncomputable section
namespace Unification.OmegaNetworks.Compression.Rounds.Input

open Sphere Finset Surface
open Sphere.Layout (Place item Alphabet)
open Unification.OmegaNetworks.Compression.Rounds.SphereScale (budget room depth size probes q)
open scoped Classical

variable {F T X : Type} [Field F] {x y : Wire} {h D u b d g r t : ℕ} {W : ℝ}
  (P : Input F x y h D u (d * b) g W) {Y : Alphabet P.Occupied}
  {z : Stage F r t T P.Occupied P.grid.Seam X} (A : Layout.Key.Source Y x y z)

def fixed (i : Place z.scene.cell) := (item z.scene.cell i).label.role = .collector

def exterior (i : Place z.scene.cell) :=
  Fintype.card {j // A.left j = i} + Fintype.card {j // A.right j = i}

/-- Numerical inputs before reindexing public and private species by
chunks. All dimensions are energies or counts on the original cells. -/
structure FinalBounds (ℓ m : ℕ) : Prop where
  near : ∀ e, let v := (A.src e).val; let w := (A.dst e).val
    w.2 = v.2 ∧ (w.1 = v.1 ∨ w.1 ∈ P.adj v.1)
  left : ∀ i, P.fixed (A.left i)
  right : ∀ i, P.fixed (A.right i)
  positions : ∀ v, (z.scene.cell v).stations.length ≤ room ℓ D g
  seams : ∀ v, Packing.degree (fun e => (A.src e, A.dst e)) v ≤ budget g
  seamEnergy : ∀ i, z.scene.level i ≤ budget g * D ^ 2 * SphereScale.energy ℓ D (d * b)
  energy : ∀ i, energyOf m (item z.scene.cell i) ≤ depth ℓ D g m (d * b)
  collected : (∑ i : {i : Place z.scene.cell // P.fixed i}, (energyOf m (item z.scene.cell i.val) : ℝ)) ≤
    budget g * (m : ℝ) * size ℓ D * W
  collectors : (Fintype.card {i : Place z.scene.cell // P.fixed i} : ℝ) * D * u ≤ budget g * W
  extMax : ∀ i, P.fixed i → P.exterior A i ≤ budget g * D * u
  extSquare : (∑ i : {i : Place z.scene.cell // P.fixed i}, (P.exterior A i.val : ℝ) ^ 2) ≤
    budget g * W * u
  light : ∀ v, Fintype.card {i : Fin (z.scene.cell v).stations.length //
    thinStation (item z.scene.cell ⟨v, i⟩)} ≤ probes ℓ D
  heavy : ∀ v, Fintype.card {i : Fin (z.scene.cell v).stations.length //
    ¬thinStation (item z.scene.cell ⟨v, i⟩)} ≤ D ^ 5
  aux : ∀ i, thinStation (item z.scene.cell i) →
    (item z.scene.cell i).a ≤ d * b ∧ (item z.scene.cell i).b ≤ d * (Routing.Private.energyConstant * b ^ 2)
  residue : ∀ i, ¬thinStation (item z.scene.cell i) → ¬P.fixed i → (item z.scene.cell i).a = 0
  keys : ∀ v, (z.footprint v).card ≤ D ^ 14
  hidden : ∀ j ∈ z.hidden, j ≤ depth ℓ D g m (d * b)
  selector : ∀ i, (Y.width i : ℝ) ≤ d * b / (q ℓ D : ℝ)

def terminalExponent (g ℓ : ℕ) :=
  Layout.Fanout.exponent (Layout.Sharing.radius (Layout.Sharing.allocation g ℓ)) ℓ

end Unification.OmegaNetworks.Compression.Rounds.Input
end

/-! # Numerical bounds after the movers have stopped -/

noncomputable section
namespace Unification.OmegaNetworks.Compression.Rounds.Input

open Finset Sphere Surface
open Unification.OmegaNetworks.Compression.Rounds.SphereScale (q budget room depth probes)
open scoped Classical
variable {F K : Type} {x y : Wire} {h D T b d g m ℓ : ℕ} {W : ℝ}
  (P : Input F x y h D T (d * b) g W)

private theorem seam_degree (hr : 0 < d * b) (v : P.Occupied) :
    Packing.degree (fun e : P.grid.Seam => e.val) v ≤ budget g := by
  have side (f : P.grid.Seam → P.Occupied)
      (hf : ∀ e, f e = e.val.1 ∨ f e = e.val.2) : Fintype.card {e // f e = v} ≤ 2 * g := by
    refine le_trans ?_ (P.ports_bound hr v)
    rw [Fintype.card_subtype]
    apply card_le_card
    intro e he
    have hv := (mem_filter.mp he).2
    simp only [Grid.ports, mem_filter_univ]
    rcases hf e with h|h
    · exact .inl (h.symm.trans hv)
    · exact .inr (h.symm.trans hv)
  have h₁ := side (fun e => e.val.1) (fun _ => .inl rfl)
  have h₂ := side (fun e => e.val.2) (fun _ => .inr rfl)
  have hh : 10000000 * (1 + 4 * g) ≤ budget g := Nat.le_mul_of_pos_right _ (by omega)
  simp only [Packing.degree, ← Nat.card_eq_fintype_card] at h₁ h₂ ⊢
  omega

variable [Field F] [Field K] [Algebra K F] (p : P.Tools K ℓ m)
  (s : P.Occupied → Routing.Private.Shape (probes ℓ D) b d)
  (sc : SphereScale.Scales g ℓ D T m b d) {z : P.Configuration p}
  (hz : (P.plant p s).Reach m (2 * g) (SphereScale.energy ℓ D (d * b)) (D ^ 5) z)

include sc hz in
theorem reached_bounds (hs : z.Stopped) {Y : Layout.Alphabet P.Occupied}
    (A : Layout.Key.Source Y x y z) (hsrc : ∀ e, A.src e = e.val.1) (hdst : ∀ e, A.dst e = e.val.2)
    (hl : ∀ i, P.fixed (A.left i)) (hr : ∀ i, P.fixed (A.right i))
    (hm : ∀ i, P.fixed i → P.exterior A i ≤ budget g * D * T)
    (he : (∑ i : {i : Layout.Place z.scene.cell // P.fixed i}, (P.exterior A i.val : ℝ) ^ 2) ≤
      budget g * W * T)
    (hy : ∀ i, (Y.width i : ℝ) ≤ d * b / (q ℓ D : ℝ)) :
    P.FinalBounds A ℓ m := by
  have hv := P.moved_visits p s sc hz
  obtain ⟨hlight, hheavy, haux, hres⟩ := P.plant_final p s sc hz hs hv
  refine ⟨?_, hl, hr, ?_, ?_, P.moved_seam p s sc hz, P.moved_energy p s sc hz,
    P.moved_total p s sc hz _, ?_, hm, he, hlight, hheavy, haux, hres, ?_, ?_, hy⟩
  · intro e
    obtain ⟨i, hi, hj⟩ := e.property.2
    rw [hsrc, hdst, ← hi, ← hj]
    exact P.contact sc.Rpos i
  · intro v
    have h := (P.moved_room p s sc hz v).1
    simp only [Cell.positions, List.length_append, List.length_map] at h
    exact (Nat.le_add_right _ _).trans h
  · simp only [hsrc, hdst, Prod.mk.eta]
    exact P.seam_degree sc.Rpos
  · have h : Fintype.card {i : Layout.Place z.scene.cell // P.fixed i} = z.collectors := by
      refine Eq.trans ?_ (Stage.card_collectors z)
      exact Fintype.card_congr (Equiv.refl _)
    rw [h]
    exact P.final_count p s sc hz hv
  · intro v
    refine (hz.footprint_bound (Stage.init_load (P.plant_controls p s) (fun _ => rfl))
      (fun _ reach => P.moved_visits p s sc reach) v).trans sc.footprint_le
  · apply Stage.Reach.hidden_le hz (by simp [plant])
    intro z hz v a ha
    obtain ⟨i, rfl⟩ := List.get_of_mem ha
    exact (Nat.le_add_left _ _).trans (P.moved_energy p s sc hz ⟨v, i⟩)

end Unification.OmegaNetworks.Compression.Rounds.Input
end

/-! # Enough auxiliary marks for every occupied cell -/

noncomputable section
namespace Unification.OmegaNetworks.Compression.Rounds.Input

open Finset Sphere
open scoped Classical
variable {F K : Type} [Field F] [Field K] [Algebra K F] {x y : Wire}
  {h D T b d g m ℓ : ℕ} {W : ℝ} (P : Input F x y h D T (d * b) g W)

omit [Field F] in
theorem probe_width (sc : SphereScale.Scales g ℓ D T m b d) (v : P.Occupied) :
    ∑ i, 4 * P.grid.width v i ≤ SphereScale.probes ℓ D := by
  apply Nat.le_of_mul_le_mul_right _ sc.Rpos
  rw [← mul_sum, mul_assoc]
  calc
    _ ≤ 4 * (200 * D * T) := Nat.mul_le_mul_left _ (P.grid_width v)
    _ ≤ 4 * (200 * D * (2 * (d * b * SphereScale.size ℓ D))) := by gcongr; exact sc.upper
    _ = _ := by unfold SphereScale.probes; ring

theorem tools_exist (sc : SphereScale.Scales g ℓ D T m b d)
    (hK : SphereScale.Ready K ℓ D g m b d) : Nonempty (P.Tools K ℓ m) := by
  refine ⟨fun v => Classical.choice ?_⟩
  exact hK F _ _ _ inferInstance inferInstance (P.grid.template K P.weight v)
    (P.probe_width sc v) (P.stations_bound v) (P.ports_bound sc.Rpos v)

end Unification.OmegaNetworks.Compression.Rounds.Input
end

/-! # Binary width of the original private selectors -/

noncomputable section
namespace Unification.OmegaNetworks.Compression.Rounds.Input
open Sphere SphereScale

variable {F K : Type} [Field F] [Field K] [Algebra K F] {x y : Wire}
  {h D T b d g m ℓ : ℕ} {W : ℝ}
  (P : Input F x y h D T (d * b) g W) (p : P.Tools K ℓ m)

abbrev selectors : Layout.Alphabet P.Occupied where
  state i := Fin (p i).program.labels
  width i := Nat.clog 2 (p i).program.labels
  code i := Layout.binaryCode (Fin (p i).program.labels) _ (by
    rw [Fintype.card_fin]
    exact Nat.le_pow_clog (by decide) _)

/-- The species ratio makes the target width integral. -/
theorem selector_le (hc : Scales g ℓ D T m b d) (i : P.Occupied) :
    ((P.selectors p).width i : ℝ) ≤ d * b / (q ℓ D : ℝ) := by
  let n := d * m * q ℓ D ^ 3
  have hn : d * b = n * q ℓ D := by unfold n; rw [hc.block]; ring
  have hq : (0 : ℝ) < q ℓ D := Nat.cast_pos.mpr hc.qpos
  have hd : (d : ℝ) * b = n * (q ℓ D : ℝ) := by exact_mod_cast hn
  have hr : rate ℓ D * d * b = (n : ℝ) / 4 := by
    unfold rate
    rw [mul_assoc, hd]
    field_simp
  have hlog : (1 / 4 : ℝ) ≤ Real.log 2 := by
    have ht := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2⁻¹)
    rw [Real.log_inv] at ht
    linarith
  have bound : ((p i).program.labels : ℝ) ≤ (2 : ℝ) ^ n := calc
    _ ≤ Real.exp (rate ℓ D * d * b) := (p i).small
    _ ≤ Real.exp ((n : ℝ) * Real.log 2) := by
      rw [hr, div_eq_mul_one_div]
      exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hlog (Nat.cast_nonneg _))
    _ = _ := by rw [Real.exp_nat_mul, Real.exp_log (by norm_num)]
  rw [hd, mul_div_cancel_right₀ _ hq.ne']
  exact Nat.cast_le.mpr (Nat.clog_le_of_le_pow (by exact_mod_cast bound))

end Unification.OmegaNetworks.Compression.Rounds.Input
end

/-! # Realizing the ordinary inputs of a reachable stage -/

noncomputable section
namespace Unification.OmegaNetworks.Compression.Rounds.Input
open Sphere Surface SphereScale Routing.Private
open scoped Classical

variable {F K : Type} [Field F] [Field K] [Algebra K F] {x y : Wire}
  {h D T b d g m ℓ H U : ℕ} {W : ℝ}
  (P : Input F x y h D T (d * b) g W) (p : P.Tools K ℓ m)
  (s : P.Occupied → Shape (probes ℓ D) b d)
  {z : P.Configuration p} (hz : (P.plant p s).Reach m (2 * g) H U z)

/-- The original port names still determine all exterior bits. Other
information enters only through connected footprints. -/
def shared (hR : 0 < d * b) :
    Layout.Key.Source (P.selectors p) x y z where
  src e := e.val.1
  dst e := e.val.2
  meets v j hj := by
    apply ((P.plant_layout p s hR).incident v j.1).mp
    rw [← hz.ports_eq]
    exact List.mem_map_of_mem hj
  tracks := hz.tracks (P.plant_layout p s hR) (P.plant_controls p s) tracks_init
  left i := P.draw p s hz (.inl i)
  right i := P.draw p s hz (.inr i)
  init a b c := ((a, b), c)
  keys := P.keyEq p
  ext := P.extEq p
  controls := hz.controls (P.plant_controls p s)
  original := fun _ _ _ _ _ _ _ h => h
  exterior i j he _ _ _ _ _ _ hl hr k hk := by
    have hh := P.draw_eq p s hz k i (he.trans (congrArg some hk.symm))
    cases k with
    | inl k => exact hl k hh
    | inr k => exact hr k hh

end Unification.OmegaNetworks.Compression.Rounds.Input
end
