-- SPDX-License-Identifier: Apache-2.0
-- Adapted to the local tensor and price definitions.
import Unification.OmegaNetworks.PriceElection
import Unification.OmegaNetworks.PriceAttachment

open Unification.OmegaNetworks.Compression.Rounds

/-! # Passing the budget for old labels through a reset -/

noncomputable section
namespace Unification.OmegaNetworks.Compression.Assembly.History.Reset

open Coloring Packing Finset
open scoped Classical

variable {T F : Type} [Field F] [Fintype T] {x y : Wire} {L : Fringe x y T} {h u a : ℕ}
  {G : HostNet F L h u} {S : Scheme F} {r : S.format.obj} (p : S.Posting r G)
  {B' W : ℝ} {Hcap D : ℕ}
  (q : ResetResult F a G.N G.src G.dst G.ix G.load u B' W Hcap D)
  (v : Cell a × q.vertex)

local notation "Q" => G.afterReset q

theorem footprint_reset :
    push q.owner (fun t => (G.footprint t : ℝ)) v ≤ (Q).footprint v.swap := by
  let f := Prod.swap ∘ q.owner
  have he : push q.owner (fun t => (G.footprint t : ℝ)) v =
      push f (fun t => (G.footprint t : ℝ)) v.swap := by
    apply sum_congr rfl
    intro i _
    simp [f]
  have ext : push f (fun t => (G.tetherLoad t : ℝ)) v.swap = (Q).tetherLoad v.swap := by
    unfold HostNet.tetherLoad
    erw [← exterior_comp, port_load]
  have past : push f (fun t => (G.past t + degree G.pair t * u : ℕ)) v.swap =
      (Q).past v.swap := by
    change _ = (G.carried f v.swap : ℝ)
    simp only [HostNet.carried, Nat.cast_sum, Nat.cast_ite, Nat.cast_zero, push]
  have add : push f (fun t => (G.footprint t : ℝ)) v.swap =
      push f (fun t => (G.past t + degree G.pair t * u : ℕ)) v.swap +
        push f (fun t => (G.tetherLoad t : ℝ)) v.swap := by
    unfold push
    rw [← sum_add_distrib]
    refine sum_congr rfl fun t _ => ?_
    split_ifs
    · simp only [HostNet.footprint, Nat.cast_add]; exact add_right_comm _ _ _
    · exact (add_zero _).symm
  rw [he, add, ext, past]
  simp only [HostNet.footprint, Nat.cast_add]
  exact le_add_of_nonneg_right (Nat.cast_nonneg (α := ℝ) _)

def Charged (o : B S.ℓ ≃ B S.ℓ) (unit cost : ℕ) :=
  ∀ t : G.V × Cell h, 0 < G.tetherLoad t + degree G.pair t * u →
    Dense.used (o ((r (p.host t.1)).2 (p.block t.2))).val * unit ≤ cost * G.footprint t

variable {o : B S.ℓ ≃ B S.ℓ} {unit cost : ℕ}

theorem inherited_charge (tag : Charged p o unit cost) (hu : 0 < unit) :
    inherited p q v o * unit ≤ cost * (Q).footprint v.swap := by
  let c : ℝ := (cost : ℝ) / unit
  have hc : 0 ≤ c := by unfold c; positivity
  have hu' : (0 : ℝ) < unit := Nat.cast_pos.mpr hu
  let mass (t : G.V × Cell h) := c * (G.footprint t : ℝ)
  have hh := inherited_le p q v o mass (fun t => mul_nonneg hc (Nat.cast_nonneg _)) (by
    intro w hw
    let t := G.units.place w
    have ht := tag t (G.arity_active w hw)
    rw [oldLabel, p.vertex_eq]
    change (Dense.used (o ((r (p.host t.1)).2 (p.block t.2))).val : ℝ) ≤
      (cost : ℝ) / unit * G.footprint t
    rw [div_mul_eq_mul_div, le_div_iff₀ hu']
    exact_mod_cast ht)
  have hm : push q.owner mass v ≤ c * (Q).footprint v.swap := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (footprint_reset q v) hc)
    have ee := push_div q.owner (fun t => (G.footprint t : ℝ)) c⁻¹ v
    simp only [div_inv_eq_mul, mul_comm _ c] at ee
    exact ee.le
  have hh := hh.trans hm
  rw [show c = (cost : ℝ) / unit from rfl, div_mul_eq_mul_div, le_div_iff₀ hu'] at hh
  exact_mod_cast hh

theorem inherited_bound (tag : Charged p o unit cost) (hu : 0 < unit) (b : ℕ)
    (hm : (Q).mass ≤ L.cap) (hl : 89 * B' ≤ (b : ℝ) * unit) :
    inherited p q v o ≤ cost * (2 ^ L.discount * b) := by
  have hp : (Q).footprint v.swap ≤ 2 ^ L.discount * b * unit := by
    have hload := (G.reset_load q v.2 v.1).trans hl
    have he := ((Q).footprint_le hm v.swap).trans (mul_le_mul_of_nonneg_left hload (by positivity))
    rw [← mul_assoc] at he
    exact_mod_cast he
  apply Nat.le_of_mul_le_mul_right _ hu
  rw [mul_assoc]
  exact (inherited_charge p q v tag hu).trans (Nat.mul_le_mul_left _ hp)

end Unification.OmegaNetworks.Compression.Assembly.History.Reset
end

/-! # Sufficient load and label budgets for a host reset -/

noncomputable section
namespace Unification.OmegaNetworks.Compression.Assembly.History.Reset

open Packing Coloring
open scoped Classical
variable {T F : Type} [Field F] [Fintype T] {x y : Wire} {L : Fringe x y T} {h u a : ℕ}
  {G : HostNet F L h u} {S : Scheme F} {r : S.format.obj} (p : S.Posting r G)
  {B' W : ℝ} {Hcap D : ℕ}
  (q : ResetResult F a G.N G.src G.dst G.ix G.load u B' W Hcap D)
  {unit cost b : ℕ}

theorem seats_fit (v : Cell a × q.vertex) (hu : 0 < unit) (hle : unit ≤ u)
    (hw : ∀ j, u ≤ p.toPresentation.borderWidth j) (hb : 89 * B' ≤ (b : ℝ) * unit) :
    Fintype.card (Hidden q v) ≤ b ∧ Fintype.card (Live q v) ≤ b ∧ Fintype.card (Visible p q v) ≤ b := by
  have fit (n : ℕ) (hn : (n : ℝ) * u ≤ 89 * B') : n ≤ b := by
    apply Nat.le_of_mul_le_mul_right _ hu
    have hh : (n : ℝ) * unit ≤ (b : ℝ) * unit :=
      (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hle) (Nat.cast_nonneg _)).trans (hn.trans hb)
    exact_mod_cast hh
  exact ⟨fit _ (hidden_bound q v), fit _ (live_bound p q v hw), fit _ (visible_bound p q v hw)⟩

variable {p q} [Fintype F] {m d h' e cap : ℕ} (t : Book S u e cap)
    (A : Allocation p q (t.scheme m d h')) (nav : B m → B d → B m)

local notation "Host" => Allocation.endHost (q := q)

theorem Book.ready
    (sizes : ∀ j, t.len (t.put (p.toPresentation.borderWidth j)) = p.toPresentation.borderWidth j)
    (hop : ∀ (i : q.Survivors) z,
      nav (A.host (Host i z)) (A.index (Host i z) (Host i (!z))) = A.host (Host i (!z)))
    (hs : q.rule.Simple)
    (hn : ∀ w, G.diagram.arity w = 0 → ∀ z, Transcript.sample (G.diagram.table w) z = 1)
    (tag : Charged p t.ord unit cost) (hu : 0 < unit) (hle : unit ≤ u)
    (hw : ∀ j, u ≤ p.toPresentation.borderWidth j) (hm : (G.afterReset q).mass ≤ L.cap)
    (hb : 89 * B' ≤ (b : ℝ) * unit) (he : b ≤ 2 ^ e)
    (hc : overhead S e + cost * (2 ^ L.discount * b) ≤ cap) : t.Ready A nav where
  sizes := sizes
  hop := hop
  describe v := by
    obtain ⟨hi, hl, _⟩ := seats_fit p q v hu hle hw hb
    exact describe p q v (A.seat v) t.ord hs hn (hi.trans he) (hl.trans he)
  budget v := (Nat.add_le_add_left (inherited_bound p q v tag hu b hm hb) _).trans hc

end Unification.OmegaNetworks.Compression.Assembly.History.Reset
end

/-! # Comparing the long addresses once at every host -/

noncomputable section
namespace Unification.OmegaNetworks.Compression.Assembly.History.Reset.Tile
open Coloring Neighborhood
variable {F : Type} [Field F] (A : Template F) (n : ℕ)
local notation "m" => A.scheme.m
local notation "d" => A.scheme.d

def maskCost := A.format.width + 2 ^ m * (100 + (m + 2 ^ ((d + 1) * n))) ^ 50

theorem mask_net (hn : 0 < n) : Circuit F A.format (.vec m (coincides d n)) (mask A n) (maskCost A n) := by
  have nav : Circuit F A.format (Neighborhood.Rows m d) A.nav (A.format.width + 2 * (Neighborhood.Rows m d).width) :=
    Circuit.project (A := A.format) (D := Neighborhood.Rows m d) (fun z => .inl (z.1, .inl z.2)) (fun _ _ => rfl)
  let t := m + 2 ^ ((d + 1) * n)
  obtain ⟨s, net, hs⟩ := (cheap_walks F m d n hn).comp (cheap_equal F (Nat.le_add_right ..) (Nat.le_add_left ..))
  refine (nav.comp net).mono ?_
  have hq := Nat.two_pow_pos ((d + 1) * n)
  have hc : 2 * (2 ^ m * (100 + t) ^ 26) ≤ 2 ^ m * (100 + t) ^ 50 := calc
    _ = 2 ^ m * (2 * (100 + t) ^ 26) := mul_left_comm ..
    _ ≤ 2 ^ m * (100 + t) ^ 27 := by rw [pow_succ' (100 + t) 26]; gcongr; omega
    _ ≤ _ := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (by decide))
  change (Neighborhood.Rows m d).width + _ + s ≤ 2 ^ m * (100 + t) ^ 26 at hs
  change _ ≤ A.format.width + 2 ^ m * (100 + t) ^ 50
  omega

end Unification.OmegaNetworks.Compression.Assembly.History.Reset.Tile
end

/-! # Sending a short window to every child and group -/

noncomputable section
namespace Unification.OmegaNetworks.Compression.Assembly.History.Reset.Tile
open Coloring
variable {F : Type} (A D : Template F) (k n t : ℕ)
    (ha : D.scheme.h ≤ A.scheme.h) (hm : D.scheme.m = A.scheme.m + t)

local notation "a" => D.scheme.h
local notation "m" => A.scheme.m
local notation "d" => A.scheme.d
local notation "W" => Window.Walks n A.scheme.d (row A D.scheme.h k)
local notation "src" => pair A k

abbrev gathered := (src).pair ((Format.vec m (coincides d n)).pair (Fmt.groups m d a W))
abbrev queries := Format.vec D.scheme.m (.vec a (sample A a k n t))
def volume := 2 ^ a * (W).width

def collect (r : (src).obj) : (gathered A D k n).obj :=
  (r, mask A n r.1, Window.reads n (packet A a k ha r))

def distribute (r : (gathered A D k n).obj) : (queries A D k n t).obj :=
  fun v i =>
    let p := Match.rowIndex m t (Fin.cast (congrArg (2^·) hm) v)
    ((A.live r.1.1 p.1, p.2), (r.1.2.1, i), r.2.1 p.1, (r.2.2 p.1).2 i)

def lookupKey (r : (src).obj) : (queries A D k n t).obj :=
  fun v i => look A a k ha n t r (Fin.cast (congrArg (2^·) hm) v) i

def windowCost (N : ℕ) :=
  100 * ((src).width + packetCost A a k + maskCost A n + (gathered A D k n).width) +
    136 * (queries A D k n t).width + (n + 1) * Window.readCost m d (volume A D k n) N

variable [Field F]

private theorem distribute_net :
    Circuit F (gathered A D k n) (queries A D k n t) (distribute A D k n t hm)
      ((gathered A D k n).width + 34 * (queries A D k n t).width) := by
  apply Window.Tile.project_const
  rintro ⟨v, i, j⟩
  let p := Match.rowIndex m t (Fin.cast (congrArg (2^·) hm) v)
  rcases j with (j|j)|(j|j)|j|j
  · exact .inl ⟨.inl (.inl (.inr (p.1, .inl (.inl j)))), fun _ => rfl⟩
  · exact .inr ⟨(Format.addr t).code p.2 j, fun _ => rfl⟩
  · exact .inl ⟨.inl (.inr (.inl j)), fun _ => rfl⟩
  · exact .inr ⟨(Format.addr a).code i j, fun _ => rfl⟩
  · exact .inl ⟨.inr (.inl (p.1, j)), fun _ => rfl⟩
  · exact .inl ⟨.inr (.inr (p.1, .inr (i, j))), fun _ => rfl⟩

theorem window_net {I : Type*} {u N : ℕ} {L : Set (Table F)} (hu : 3 ≤ u)
    (hn : 0 < n) (access : Access F u L (m + d) (volume A D k n) N)
    (x : I → (src).obj)
    (hr : ∀ i, Fmt.Reciprocal (.vec A.scheme.h (.addr A.scheme.ℓ)) (x i).1.1) :
    Computes F u L src (queries A D k n t) x (lookupKey A D k n t ha hm ∘ x)
      (fun _ => 1) (windowCost A D k n t N) := by
  have send := Computes.of_map (L := L) (x := x) (Map.circuit hu (packet_net A a k ha)) (fun _ => rfl)
  have read := Window.reads_net (r := n) hu access (fun i => packet A a k ha (x i)) hr le_rfl
  have first : Circuit F src A.format Prod.fst ((src).width + 2 * A.format.width) :=
    Circuit.project Sum.inl (fun _ _ => rfl)
  have eqs := Computes.of_map (L := L) (x := x) (Map.circuit hu (first.comp (mask_net A n hn))) (fun _ => rfl)
  have copy := Computes.of_map (L := L) (x := x) (Map.circuit hu (Circuit.id F src)) (fun _ => rfl)
  have all := Computes.pair hu copy (Computes.pair hu eqs (send.comp read))
  have output := Computes.of_map (x := collect A D k n ha ∘ x) (L := L)
    (Map.circuit hu (distribute_net A D k n t hm)) (fun _ => rfl)
  have net := all.comp output
  simp only [one_mul] at net
  refine net.mono ?_
  have hv : A.format.width ≤ (src).width := by rw [Format.width_pair A.format]; omega
  unfold windowCost
  omega

end Unification.OmegaNetworks.Compression.Assembly.History.Reset.Tile
end

/-!
# Selecting a relative header from a short observation

Only one group is needed for each child. The frozen flag is
available separately at the parent. Global addresses never
enter the dictionary gate.
-/

noncomputable section
namespace Unification.OmegaNetworks.Compression.Assembly.History.Reset.Tile
open Coloring
open scoped Classical

variable {F : Type} (A D : Template F) (k n t : ℕ)
    (ha : D.scheme.h ≤ A.scheme.h) (hm : D.scheme.m = A.scheme.m + t)
local notation "m" => A.scheme.m
local notation "d" => A.scheme.d
local notation "l" => D.scheme.d
local notation "src" => pair A k
local notation "Q" => queries A D k n t

abbrev vertexFormat := Format.pair .bit (sample A D.scheme.h k n t)

def vertexKey (x : (src).obj) (v : B (m + t)) : (vertexFormat A D k n t).obj :=
  (A.frozen x.1 (Match.rowIndex m t v).1, look A D.scheme.h k ha n t x v 0)

abbrev headers := Format.vec (m + t) (Child.Suffix d t l)

def HeaderLocal {I : Type*} (x : I → (src).obj) (z : I → (headers A D t).obj) : Prop :=
  ∀ q q' v v', vertexKey A D k n t ha (x q) v = vertexKey A D k n t ha (x q') v' → z q v = z q' v'

abbrev request := Format.pair (Neighborhood.Rows m d) (.vec (m + t) (vertexFormat A D k n t))

private def take (r : (Format.pair src Q).obj) : (request A D k n t).obj :=
  (A.nav r.1.1, fun v =>
    (A.frozen r.1.1 (Match.rowIndex m t v).1, r.2 (Fin.cast (congrArg (2^·) hm.symm) v) 0))

def headerWidth := (vertexFormat A D k n t).width + (Child.Suffix d t l).width

def headerCost (N : ℕ) := 100 * ((src).width + (Q).width + (request A D k n t).width) +
  windowCost A D k n t N + 2 ^ (m + t) * (1 + headerWidth A D k n t)

variable [Field F]

private theorem take_net :
    Circuit F (.pair src Q) (request A D k n t) (take A D k n t hm)
      ((Format.pair src Q).width + 2 * (request A D k n t).width) := by
  let idx : (request A D k n t).pins → (Format.pair src Q).pins
    | .inl (v, j) => .inl (.inl (.inl (v, .inl j)))
    | .inr (v, .inl j) => .inl (.inl (.inr ((Match.rowIndex m t v).1, .inl (.inr j))))
    | .inr (v, .inr j) => .inr (Fin.cast (congrArg (2^·) hm.symm) v, 0, j)
  exact Circuit.project idx (by rintro x (⟨v, j⟩|⟨v, j|j⟩) <;> rfl)

include hm in
theorem header_net {I : Type*} (x : I → (pair A k).obj) (z : I → (headers A D t).obj)
    (h : HeaderLocal A D k n t ha x z)
    (hr : ∀ i, Fmt.Reciprocal (.vec A.scheme.h (.addr A.scheme.ℓ)) (x i).1.1) (hn : 0 < n) :
    ∃ gate : Table F, Processor.arity gate = headerWidth A D k n t ∧
      ∀ {u N : ℕ} {L : Set (Table F)}, 3 ≤ u → headerWidth A D k n t ≤ u → gate ∈ L →
      Access F u L (m + d) (volume A D k n) N →
      Computes F u L src (Child.Input m d t l) x (fun i => (A.nav (x i).1, z i))
        (fun _ => 1) (headerCost A D k n t N) := by
  let U := vertexFormat A D k n t
  let V := Child.Suffix d t l
  let gateKey (p : I × B (m + t)) := vertexKey A D k n t ha (x p.1) p.2
  let val (p : I × B (m + t)) := z p.1 p.2
  have hf : Function.FactorsThrough val gateKey := fun _ _ => h _ _ _ _
  let default' : U.obj → V.obj := fun _ => V.code.symm (fun _ => false)
  let f := Function.extend gateKey val default'
  refine ⟨lookup F U V (fun x y => @ite F (f x = y) (Classical.propDecidable _) 1 0), ?_, ?_⟩
  · simp only [Processor.arity, lookup, wd_word, headerWidth, U, V]
  intro u N L hu hw hg access
  have one : Map F u L U V f (1 + headerWidth A D k n t) := by
    rw [headerWidth, ← add_assoc]
    exact Kernel.lookup hw hg
  have first := window_net A D k n t ha hm hu hn access x hr
  have cp := Computes.of_map (x := x) (L := L) (Map.circuit hu (Circuit.id F src)) (fun _ => rfl)
  let y (i : I) : (request A D k n t).obj := (A.nav (x i).1, vertexKey A D k n t ha (x i))
  have prep := (Computes.pair hu cp first).comp (Computes.of_map (y := y)
    (Map.circuit hu (take_net A D k n t hm)) (fun _ => rfl))
  have gate := (Map.circuit hu (Circuit.id F (Neighborhood.Rows m d))).par
    (Map.vec _ (fun _ : B (m + t) => one))
  have fields (i : I) : Prod.map id (fun x v => f (x v)) (y i) = (A.nav (x i).1, z i) :=
    Prod.ext rfl (funext fun v => hf.extend_apply default' (i, v))
  have end' := Computes.of_map (x := y) gate fields
  have net := prep.comp end'
  simp only [one_mul] at net
  refine net.mono ?_
  have hv : (Neighborhood.Rows m d).width ≤ (request A D k n t).width := by
    rw [Format.width_pair]; exact Nat.le_add_right ..
  rw [Format.width_pair src Q, headerCost]
  omega

end Unification.OmegaNetworks.Compression.Assembly.History.Reset.Tile
end

/-! # One dictionary gate shared by all reset decisions -/

noncomputable section
namespace Unification.OmegaNetworks.Compression.Assembly.History.Reset.Tile
open Coloring
open scoped Classical
variable {F : Type} (A D : Template F) (k n t : ℕ)
    (ha : D.scheme.h ≤ A.scheme.h) (hm : D.scheme.m = A.scheme.m + t)
local notation "a" => D.scheme.h
local notation "m" => D.scheme.m
local notation "U" => sample A D.scheme.h k n t
local notation "V" => output A D
local notation "src" => pair A k
variable {I : Type*} (x : I → (pair A k).obj) (y : I → (whole A D).obj)

def Local : Prop :=
  ∀ q q' v v' i i',
    lookupKey A D k n t ha hm (x q) v i = lookupKey A D k n t ha hm (x q') v' i' →
    part A D (y q) v i = part A D (y q') v' i'

def printWidth := (U).width + (V).width
def printCost (N H : ℕ) := 20 * (src).width + H + windowCost A D k n t N +
  2 ^ m * (2 ^ a * (1 + printWidth A D k n t)) + 4 * assembleCost A D

private theorem depends (h : Local A D k n t ha hm x y) :
    ∃ f : (U).obj → (V).obj, ∀ q v i, f (lookupKey A D k n t ha hm (x q) v i) = part A D (y q) v i := by
  have hx (z : (U).obj) : ∃ o : (V).obj,
      ∀ q v i, lookupKey A D k n t ha hm (x q) v i = z → o = part A D (y q) v i := by
    by_cases hs : ∃ q v i, lookupKey A D k n t ha hm (x q) v i = z
    · obtain ⟨q, v, i, hq⟩ := hs
      exact ⟨part A D (y q) v i, fun q' v' i' ht => h _ _ _ _ _ _ (hq.trans ht.symm)⟩
    · exact ⟨(V).code.symm (fun _ => false), fun q v i he => (hs ⟨q, v, i, he⟩).elim⟩
  choose f hf using hx
  exact ⟨f, fun q v i => hf _ _ _ _ rfl⟩

theorem print_net [Field F] (h : Local A D k n t ha hm x y)
    (hr : ∀ i, Fmt.Reciprocal (.vec A.scheme.h (.addr A.scheme.ℓ)) (x i).1.1) (hn : 0 < n) :
    ∃ gate : Table F, Processor.arity gate = printWidth A D k n t ∧
      ∀ {u N H : ℕ} {L : Set (Table F)}, 3 ≤ u → printWidth A D k n t ≤ u → gate ∈ L →
      Access F u L (A.scheme.m + A.scheme.d) (volume A D k n) N →
      Computes F u L src (graph D) x (fun i => header D (y i).1) (fun _ => 1) H →
      Computes F u L src (whole A D) x y (fun _ => 1) (printCost A D k n t N H) := by
  obtain ⟨f, hf⟩ := depends A D k n t ha hm x y h
  refine ⟨lookup F U V (fun x y => @ite F (f x = y) (Classical.propDecidable _) 1 0), ?_, ?_⟩
  · simp only [Processor.arity, lookup, wd_word, printWidth]
  intro u N H L hu hw hg access heads
  have one : Map F u L U V f (1 + printWidth A D k n t) :=
    by rw [printWidth, ← add_assoc]; exact Kernel.lookup hw hg
  have rows := Map.vec _ (fun _ : B m => Map.vec _ (fun _ : B a => one))
  have fields : Computes F u L (queries A D k n t) (body A D) (lookupKey A D k n t ha hm ∘ x)
      (fun i => part A D (y i)) (fun _ => 1) (2 ^ m * (2 ^ a * (1 + printWidth A D k n t))) := by
    refine Computes.of_map rows ?_
    intro q; funext v i; exact hf q v i
  have area := window_net A D k n t ha hm hu hn access x hr
  have all := Computes.pair hu heads (area.comp fields)
  have net := all.comp (Computes.of_map (y := y) (Map.circuit hu (assemble_net A D))
    (fun i => assemble_part A D (y i)))
  simp only [one_mul] at net
  exact net.mono (by unfold printCost; omega)

end Unification.OmegaNetworks.Compression.Assembly.History.Reset.Tile
end

/-! # Issuing attachment requests from the reset windows -/

noncomputable section
namespace Unification.OmegaNetworks.Compression.Assembly.History.Reset.Tile

open Coloring
open scoped Classical
variable {F : Type} (A D : Template F) (T : Attachment A) (k n t slots : ℕ)
    (ha : D.scheme.h ≤ A.scheme.h) (hm : D.scheme.m = A.scheme.m + t)
local notation "U" => sample A D.scheme.h k n t
local notation "V" => Format.pair Format.bit (T.orders D slots 0)
local notation "src" => pair A k
variable {I : Type*} (x : I → (pair A k).obj) (qs : I → Attachment.Query T D slots 0)

def QueryLocal : Prop :=
  ∀ q q' v v' i i',
    lookupKey A D k n t ha hm (x q) v i = lookupKey A D k n t ha hm (x q') v' i' →
    ((qs q).ticketAt v i).2 = ((qs q').ticketAt v' i').2

def queryWidth := (U).width + (V).width
def queryCost (N H : ℕ) :=
  4 * T.format.width + 20 * (src).width + H + windowCost A D k n t N +
    2 ^ D.scheme.m * (2 ^ D.scheme.h * (1 + queryWidth A D T k n t slots))

private theorem ticket (h : QueryLocal A D T k n t slots ha hm x qs) :
    ∃ f : (U).obj → (V).obj,
      ∀ q v i, f (lookupKey A D k n t ha hm (x q) v i) = ((qs q).ticketAt v i).2 := by
  have hx (z : (U).obj) : ∃ o : (V).obj,
      ∀ q v i, lookupKey A D k n t ha hm (x q) v i = z → o = ((qs q).ticketAt v i).2 := by
    by_cases hs : ∃ q v i, lookupKey A D k n t ha hm (x q) v i = z
    · obtain ⟨q, v, i, hq⟩ := hs
      exact ⟨_, fun q' v' i' ht => h q q' v v' i i' (hq.trans ht.symm)⟩
    · exact ⟨(V).code.symm (fun _ => false), fun q v i he => (hs ⟨q, v, i, he⟩).elim⟩
  choose f hf using hx
  exact ⟨f, fun q v i => hf _ _ _ _ rfl⟩

/-- The separate dictionary gate emits all local controls. Its input
window and the fresh core use the same reset data. -/
theorem query_net [Field F] (h : QueryLocal A D T k n t slots ha hm x qs)
    (hr : ∀ i, Fmt.Reciprocal (.vec A.scheme.h (.addr A.scheme.ℓ)) (x i).1.1) (hn : 0 < n) :
    ∃ gate : Table F, Processor.arity gate = queryWidth A D T k n t slots ∧
      ∀ {u N H : ℕ} {L : Set (Table F)}, 3 ≤ u → queryWidth A D T k n t slots ≤ u → gate ∈ L →
      Access F u L (A.scheme.m + A.scheme.d) (volume A D k n) N →
      Computes F u L src D.format x (fun i => (qs i).fresh) (fun _ => 1) H →
      Computes F u L (T.format.pair src) (T.Requests D slots 0)
        (fun i => ((qs i).old, x i)) (fun i => (qs i).requests) (fun _ => 1)
        (queryCost A D T k n t slots N H) := by
  obtain ⟨f, hf⟩ := ticket A D T k n t slots ha hm x qs h
  refine ⟨lookup F U V (fun x y => @ite F (f x = y) (Classical.propDecidable _) 1 0), ?_, ?_⟩
  · simp only [Processor.arity, lookup, wd_word, queryWidth]
  intro u N H L hu hw hg access fresh
  have one : Map F u L U V f (1 + queryWidth A D T k n t slots) :=
    by rw [queryWidth, ← add_assoc]; exact Kernel.lookup hw hg
  have rows := Map.vec _ (fun _ : B D.scheme.m => Map.vec _ (fun _ : B D.scheme.h => one))
  have data : Computes F u L (queries A D k n t) (.vec D.scheme.m (.vec D.scheme.h V))
      (lookupKey A D k n t ha hm ∘ x) (fun i v j => ((qs i).ticketAt v j).2) (fun _ => 1)
      (2 ^ D.scheme.m * (2 ^ D.scheme.h * (1 + queryWidth A D T k n t slots))) := by
    refine Computes.of_map rows ?_
    intro i; funext v j; exact hf i v j
  have area := window_net A D k n t ha hm hu hn access x hr
  have keep := Computes.of_map (x := fun i => (qs i).old) (L := L) (Map.circuit hu (Circuit.id F T.format))
    (fun _ => rfl)
  have all := keep.par (Computes.pair hu fresh (area.comp data))
  simp only [one_mul] at all
  exact all.mono (by unfold queryCost; omega)

end Unification.OmegaNetworks.Compression.Assembly.History.Reset.Tile
end

/-! # One short lookup table computes all reset records -/

noncomputable section
namespace Unification.OmegaNetworks.Compression.Assembly.History.Reset.Board
open Packing Coloring Setup
open scoped Classical
variable {F : Type} [Field F] [Fintype F] {A : Template F} {u a Δ D Y w k n : ℕ} {W cost : ℝ}
  [NeZero Y] [NeZero w] {U V : Setup A.scheme A.scheme.h u a Δ D Y w W}
  {b : Board A U k} {c : Board A V k}
  {R : Rotor F Y w} {fit : U.Fits R cost} {fit' : V.Fits R cost}
  {e cap t d : ℕ} {B' : Book A.scheme u e cap}
  {L : U.Layout R fit B' (A.scheme.m + t) d} {L' : V.Layout R fit' B' (A.scheme.m + t) d}
  {g g' : (Child.Graph (A.scheme.m + t) d).obj}
  {locate : Coord R A.scheme.h a Δ ↪ B t}
  (M : Template.Meter)
local notation "E" => A.resetTarget B' M (A.scheme.m + t) d a

theorem part_eq (hn : A.scheme.h - a + 8 ≤ n) (hD : 0 < D)
    (delayed : A.full = false → A.scheme.h - a ≤ 32 * Nat.clog 2 (2 * D))
    (hp : Placed A L locate) (hq : Placed A L' locate) (ha : Ranked L) (hb : Ranked L')
    (hi : ∀ v z σ, Sample b c v z σ n → IndexAgrees L L' (path v z) σ v z)
    (hu : ∀ t, U.G.diagram.arity t = 0 → ∀ x, Transcript.sample (U.G.diagram.table t) x = 1)
    (hv : ∀ t, V.G.diagram.arity t = 0 → ∀ x, Transcript.sample (V.G.diagram.table t) x = 1)
    (hs : B'.Ready L g.1) (ht : B'.Ready L' g'.1)
    {i j : B (A.scheme.m + t)} {x y : B a}
    (he : Tile.look A a k U.groups n t b.tape i x = Tile.look A a k V.groups n t c.tape j y) :
    Tile.part A E (emitted M L g (parent A t)) i x =
      Tile.part A E (emitted M L' g' (parent A t)) j y := by
  rcases matched hp hq he with ⟨hl, hr⟩|⟨σ, v, z, loc, rfl, rfl, rfl, rfl, h⟩
  · exact (emitted_vacant M L g (parent A t) hl x).trans (emitted_vacant M L' g' (parent A t) hr y).symm
  · exact h.cell hn hD delayed ha hb (hi v z σ h) hu hv loc M hs ht hp.block hq.block (parent A t)

end Unification.OmegaNetworks.Compression.Assembly.History.Reset.Board
end

/-! # Locality of the graph header from a single group's sample -/

noncomputable section
namespace Unification.OmegaNetworks.Compression.Assembly.History.Reset.Board
open Packing Coloring Setup
open scoped Classical
variable {F : Type} [Field F] [Fintype F] {A : Template F} {u a Δ D Y w k n : ℕ} {W cost : ℝ}
  [NeZero Y] [NeZero w] {U V : Setup A.scheme A.scheme.h u a Δ D Y w W}
  {b : Board A U k} {c : Board A V k}
  {R : Rotor F Y w} {fit : U.Fits R cost} {fit' : V.Fits R cost}
  {e cap t d : ℕ} {B' : Book A.scheme u e cap}
  {L : U.Layout R fit B' (A.scheme.m + t) d} {L' : V.Layout R fit' B' (A.scheme.m + t) d}
  {locate : Coord R A.scheme.h a Δ ↪ B t}
  (M : Template.Meter)
local notation "E" => A.resetTarget B' M (A.scheme.m + t) d a

theorem vertex_eq (hp : Placed A L locate) (hq : Placed A L' locate)
    (f g : B (A.scheme.m + t) → (Child.Suffix A.scheme.d t d).obj)
    (idle : ∀ i j, i ∉ Set.range L.host → j ∉ Set.range L'.host →
      (Match.rowIndex _ t i).2 = (Match.rowIndex _ t j).2 → f i = g j)
    (active : ∀ v z σ loc, Preview b.read c.read (path v z) n → (U.G.frozen v ↔ V.G.frozen z) →
      f (L.host (U.station R fit σ v loc).2) = g (L'.host (V.station R fit' σ z loc).2))
    {i j : B (A.scheme.m + t)}
    (he : Tile.vertexKey A E k n t U.groups b.tape i = Tile.vertexKey A E k n t V.groups c.tape j) :
    f i = g j := by
  obtain ⟨hf, hl⟩ := Prod.mk.inj he
  change Tile.look A a k U.groups n t b.tape i 0 = Tile.look A a k V.groups n t c.tape j 0 at hl
  rcases matched hp hq hl with ⟨hs, ht⟩ | ⟨σ, v, z, loc, _, _, rfl, rfl, h⟩
  · exact idle _ _ hs ht (congrArg (fun x => x.1.2) hl)
  apply active v z σ loc h.look.preview
  rw [← b.frozen, ← c.frozen]
  simp only [hp.host, hq.host, Equiv.apply_symm_apply] at hf
  rw [hf]

end Unification.OmegaNetworks.Compression.Assembly.History.Reset.Board
end

/-! # Choosing a layout and common header for each input branch -/

noncomputable section
namespace Unification.OmegaNetworks.Compression.Assembly.History.Reset.Setup
open Packing Coloring
open scoped Classical
variable {F : Type} [Field F] [Fintype F] {A : Template F} {u a Δ D Y w k : ℕ} {W cost : ℝ}
  [NeZero Y] [NeZero w] {I : Type*} (U : I → Setup A.scheme A.scheme.h u a Δ D Y w W)
  (R : Rotor F Y w) (fit : ∀ i, (U i).Fits R cost) (boards : ∀ i, Board A (U i) k)
  {e cap : ℕ} (b : Book A.scheme u e cap) (M : Template.Meter) (ha : a ≤ A.scheme.h)
local notation "E" => (A.reset R Δ D a b M)
local notation "t" => (Child.extra R Δ (A.scheme.h - a))
local notation "mx" => (A.scheme.m + t)
local notation "dx" => (Child.width D Y A.full)
local notation "n" => (A.scheme.h - a + 8)

structure Selection where
  layout : ∀ i, (U i).Layout R (fit i) b mx dx
  graph : I → (Child.Graph mx dx).obj
  address : Coord R A.scheme.h a Δ ↪ B t
  placed : ∀ i, Placed A (layout i) address
  ranked : ∀ i, Ranked (layout i)
  agree : ∀ i j v z σ, Board.Sample (boards i) (boards j) v z σ n →
    IndexAgrees (layout i) (layout j) (Board.path v z) σ v z
  describes : ∀ i, Child.Describes (m := mx) (d := dx) A.full
    ((U i).graph R (fit i)) (layout i).host (layout i).index (graph i)
  headers : I → (Tile.headers A E t).obj
  control : Tile.HeaderLocal A E k n t ha (fun i => (boards i).tape) headers
  build : ∀ i, Child.build A.scheme.m A.scheme.d t dx (A.nav (boards i).tape.1, headers i) = graph i

namespace Selection
variable {U R fit boards b M ha} (s : Selection U R fit boards b M ha)

abbrev output (i : I) : (Tile.whole A E).obj :=
  emitted M (s.layout i) (s.graph i) (parent A t)

theorem fields (hD : 0 < D) (delayed : A.full = false → A.scheme.h - a ≤ 32 * Nat.clog 2 (2 * D))
    (neutral : ∀ i v, (U i).G.diagram.arity v = 0 → ∀ x, Transcript.sample ((U i).G.diagram.table v) x = 1)
    (ready : ∀ i, b.Ready (s.layout i) (s.graph i).1) :
    Tile.Local A E k n t ha rfl (fun i => (boards i).tape) s.output := by
  intro i j _ _ _ _ eq
  exact Board.part_eq M le_rfl hD delayed (s.placed i) (s.placed j) (s.ranked i) (s.ranked j)
    (s.agree i j) (neutral i) (neutral j) (ready i) (ready j) eq

end Selection
end Unification.OmegaNetworks.Compression.Assembly.History.Reset.Setup
end

/-! # A single controlled layout across all branches of a reset -/

noncomputable section
namespace Unification.OmegaNetworks.Compression.Assembly.History.Reset.Setup
open Packing Coloring
open scoped Classical
variable {F : Type} [Field F] [Fintype F] {A : Template F} {u a Δ D Y w k : ℕ} {W cost : ℝ}
  [NeZero Y] [NeZero w] {I : Type*} (U : I → Setup A.scheme A.scheme.h u a Δ D Y w W)
  (R : Rotor F Y w) (fit : ∀ i, (U i).Fits R cost) (boards : ∀ i, Board A (U i) k)
  {e cap : ℕ} (b : Book A.scheme u e cap) (M : Template.Meter) (ha : a ≤ A.scheme.h)
local notation "E" => (A.reset R Δ D a b M)
local notation "ex" => (Child.extra R Δ (A.scheme.h - a))
local notation "mx" => (A.scheme.m + ex)
local notation "dx" => (Child.width D Y A.full)
local notation "n" => (A.scheme.h - a + 8)

def select (room : ∀ i, (U i).Room R (fit i) (E).scheme) :
    Selection U R fit boards b M ha := by
  let idx i := (U i).index R (fit i) A.full
  let hd i := (U i).desc R (fit i) A.full
  let L i := (U i).arrange R (fit i) b (idx i) (room i)
  have place i := (U i).arrange_placed R (fit i) b (idx i) (room i)
  refine ⟨L, fun i => Child.build _ _ _ _ (A.nav (boards i).tape.1, hd i),
    Child.code R Δ (A.scheme.h - a), place, fun i => (U i).arrange_ranked R (fit i) b (idx i) (room i),
    ?_, fun i => (U i).describes R (fit i) (boards i), hd, ?_, fun _ => rfl⟩
  · intro i j v z σ h v' z' hr loc loc'
    apply h.look.preview.idx_match R (fit i) (fit j) (k := 0) (by omega)
    · rw [station_parts, station_parts]
      exact Board.start v z
    · rw [station_parts, station_parts]
    · rw [station_parts, station_parts]
      exact h.look.widen (by omega) hr
    · rw [station_parts, station_parts]
  · intro i j x y h
    apply Board.vertex_eq M (place i) (place j) (hd i) (hd j) _ _ h
    · intro v z hv hz he
      unfold hd
      rw [desc_vacant _ _ _ _ _ hv, desc_vacant _ _ _ _ _ hz, he]
    · intro v z σ loc p frozen
      change hd i ((U i).host R (fit i) _) = hd j ((U j).host R (fit j) _)
      unfold hd
      refine ((U i).desc_live R (fit i) A.full _).trans (Eq.trans ?_ ((U j).desc_live R (fit j) A.full _).symm)
      apply p.suffix_eq R (fit i) (fit j) (k := 0) (by omega)
      · rw [station_parts, station_parts]
        exact Board.start v z
      · rw [station_parts, station_parts]
      · change (U i).G.frozen (((U i).result R (fit i)).origin _) ↔
          (U j).G.frozen (((U j).result R (fit j)).origin _)
        rw [station_owner, station_owner]
        exact frozen

end Unification.OmegaNetworks.Compression.Assembly.History.Reset.Setup
end

/-! # The two local gates that write a reset from summarized inputs -/

noncomputable section
namespace Unification.OmegaNetworks.Compression.Assembly.History.Reset.Tile
open Coloring
open scoped Classical

variable {F : Type} [Field F]

private theorem build_net {m d t l j u : ℕ} {L : Set (Table F)} (hm : j = m + t) (hu : 3 ≤ u) :
    Map F u L (Child.Input m d t l) (Child.Graph j l)
      (fun x => cast (congrArg (fun i => (Child.Graph i l).obj) hm.symm) (Child.build m d t l x))
      (4 * Child.buildCost m d t l) := by
  subst j
  exact Map.circuit hu (Child.build_net F m d t l)

variable (A D : Template F) (k n t : ℕ) (ha : D.scheme.h ≤ A.scheme.h) (hm : D.scheme.m = A.scheme.m + t)
local notation "m" => A.scheme.m
local notation "d" => A.scheme.d
local notation "l" => D.scheme.d

theorem writer_net {I : Type*} (x : I → (pair A k).obj) (y : I → (whole A D).obj)
    (z : I → (headers A D t).obj) (fields : Local A D k n t ha hm x y)
    (control : HeaderLocal A D k n t ha x z)
    (build : ∀ i, cast (congrArg (fun v => (Child.Graph v l).obj) hm.symm)
      (Child.build m d t l (A.nav (x i).1, z i)) = header D (y i).1)
    (hr : ∀ i, Fmt.Reciprocal (.vec A.scheme.h (.addr A.scheme.ℓ)) (x i).1.1) (hn : 0 < n) :
    ∃ f g : Table F, Processor.arity f = printWidth A D k n t ∧ Processor.arity g = headerWidth A D k n t ∧
      ∀ {u N : ℕ} {L : Set (Table F)}, 3 ≤ u → printWidth A D k n t ≤ u → headerWidth A D k n t ≤ u →
      f ∈ L → g ∈ L → Access F u L (m + d) (volume A D k n) N →
      Computes F u L (pair A k) (whole A D) x y (fun _ => 1)
        (printCost A D k n t N (headerCost A D k n t N + 4 * Child.buildCost m d t l)) := by
  obtain ⟨f, hf, body⟩ := print_net A D k n t ha hm x y fields hr hn
  obtain ⟨g, hg, head⟩ := header_net A D k n t ha hm x z control hr hn
  refine ⟨f, g, hf, hg, ?_⟩
  intro u N L hu hp hq h₁ h₂ access
  have next := (head hu hq h₂ access).comp (Computes.of_map
    (y := fun i => header D (y i).1) (build_net (L:=L) hm hu) build)
  simp only [one_mul] at next
  exact body hu hp h₁ access next

end Unification.OmegaNetworks.Compression.Assembly.History.Reset.Tile
end

/-! # Writing the reset network and its frozen-station controls -/

noncomputable section
namespace Unification.OmegaNetworks.Compression.Assembly.History.Reset.Tile
open Coloring
open scoped Classical

variable {F : Type} (A D : Template F) (T : Attachment A) (k n t slots : ℕ)
  (ha : D.scheme.h ≤ A.scheme.h) (hm : D.scheme.m = A.scheme.m + t)

def attachedWidth :=
  max (max (printWidth A D k n t) (headerWidth A D k n t)) (queryWidth A D T k n t slots)

def attachedCost (N : ℕ) :=
  queryCost A D T k n t slots N
    (printCost A D k n t N (headerCost A D k n t N +
      4 * Child.buildCost A.scheme.m A.scheme.d t D.scheme.d) +
      4 * ((whole A D).width + 2 * D.format.width))

/-- The dictionary contains at most three local tables, independent
of the state, host, group and old attachment labels. -/
theorem attached_net [Field F] {I : Type*} (x : I → (pair A k).obj)
    (qs : I → Attachment.Query T D slots 0) (z : I → (headers A D t).obj)
    (hloc : Local A D k n t ha hm x (fun i => ((qs i).fresh, (qs i).M.commands)))
    (hheader : HeaderLocal A D k n t ha x z)
    (hbuild : ∀ i, cast (congrArg (fun v => (Child.Graph v D.scheme.d).obj) hm.symm)
      (Child.build A.scheme.m A.scheme.d t D.scheme.d (A.nav (x i).1, z i)) = header D (qs i).fresh)
    (hquery : QueryLocal A D T k n t slots ha hm x qs)
    (hr : ∀ i, Fmt.Reciprocal (.vec A.scheme.h (.addr A.scheme.ℓ)) (x i).1.1) (hn : 0 < n) :
    ∃ gates : Finset (Table F), gates.card ≤ 3 ∧
      (∀ f ∈ gates, Processor.arity f ≤ attachedWidth A D T k n t slots) ∧
      ∀ {u N : ℕ} {L : Set (Table F)}, 3 ≤ u → attachedWidth A D T k n t slots ≤ u →
      (∀ f ∈ gates, f ∈ L) → Access F u L (A.scheme.m + A.scheme.d) (volume A D k n) N →
      Computes F u L (T.format.pair (pair A k)) (T.Requests D slots 0)
        (fun i => ((qs i).old, x i)) (fun i => (qs i).requests) (fun _ => 1)
        (attachedCost A D T k n t slots N) := by
  let y (i : I) : (whole A D).obj := ((qs i).fresh, (qs i).M.commands)
  obtain ⟨f, g, hf, hg, write⟩ := writer_net A D k n t ha hm x y z hloc hheader hbuild hr hn
  obtain ⟨e, he, run⟩ := query_net A D T k n t slots ha hm x qs hquery hr hn
  refine ⟨{f, g, e}, Finset.card_le_three, ?_, ?_⟩
  · simp only [Finset.mem_insert, Finset.mem_singleton]
    rintro _ (rfl|rfl|rfl) <;> unfold attachedWidth <;> omega
  intro u N L hu hw hl access
  unfold attachedWidth at hw
  have h := write hu (by omega) (by omega) (hl f (by simp)) (hl g (by simp)) access
  have proj : Circuit F (whole A D) D.format Prod.fst ((whole A D).width + 2 * D.format.width) :=
    Circuit.project Sum.inl (fun _ _ => rfl)
  have fresh := h.comp (Computes.of_map (y := fun i => (qs i).fresh) (Map.circuit hu proj)
    (fun _ => rfl))
  simp only [one_mul] at fresh
  exact run hu (by omega) (hl e (by simp)) access fresh

end Unification.OmegaNetworks.Compression.Assembly.History.Reset.Tile
end

/-! # Record and payload widths after reattachment -/

noncomputable section
namespace Unification.OmegaNetworks.Compression.Rounds.Contraction.Case.Child
open Coloring Assembly Width Compression.BatchDescent

variable {κ : Type} [Field κ] {b d B : ℕ} {N : (i : Case κ b d B) → Template i.F}
  {δ j p : Case κ b d B → ℕ} (h : Child N δ) (hj : Short (fun i => 2 ^ j i)) (hp : Short (fun i => 2 ^ p i))
local notation "I" => Case κ b d B

include h in
theorem payload : Total (fun i : I => (Attachment.payload i.x i.y i.payload (N i).scheme.m).width) := by
  have u := (h.cost (long_const 1).row).total
  have v : Total (fun i : I => (wd i.x + wd i.y) * 1) := (outer_const 1).total
  refine (((u.add v).scale 2).left (loads.add (outer_const 1))).mono fun i => ?_
  simpa only [mul_one, Attachment.payload, Attachment.volume, add_assoc] using Fmt.width_payload (N i).scheme.m
    (Attachment.volume i.x i.y (N i).scheme.m) i.payload

include h hj in
theorem transport : Short (fun i : I => (i.A.transport (N i) (j i)).ℓ) := by
  have t : Short (fun i : I => 2 ^ (i.A.spanBits (N i))) := expMax ports.short h.spans
  have member : Short (fun i : I => i.A.member.width) := pair bit (pair (addr labels) (addr stations.short.of_exp))
  have target := pair (addr h.neighbors.of_exp) (pair (addr hj.of_exp) (addr t.of_exp))
  exact pair (addr h.bits) (vec hj (pair member (vec t (pair bit (pair bit target)))))

include h hj in
theorem shrink (c : ℕ) : Short (fun i : I => (i.A.shrink (N i) (j i) c).ℓ) := by
  have t : Short (fun i : I => 2 ^ (i.A.spanBits (N i))) := expMax ports.short h.spans
  have endpt := (((short_const 2).add h.neighbors.of_exp).add hj.of_exp).add t.of_exp
  have extra := hj.mul (((short_const 1).add stations.short.of_exp).add (t.mul endpt))
  refine ((h.bits.add ((short_const c).mul labels)).add extra).mono fun i => ?_
  exact (i.A.short_width (N i) (j i) c).le

include h hj in
theorem shrinkWidth (c : ℕ) : Short (fun i : I => i.A.shrinkWidth (N i) (j i) c) :=
  (h.transport hj).add (h.shrink hj c)

include h hj in
theorem shrinkCost (c : ℕ) : Total (fun i : I => i.A.shrinkCost (N i) (j i) c i.x i.y i.payload) := by
  have labels := h.cost (h.layer ((block_const 1).add (h.shrinkWidth hj c).block))
  exact (Cost.total ((h.format.scale 4).add labels)).add (h.payload.scale 4)

include h hj hp in
theorem orders : Short (fun i : I => (i.A.orders (N i) (j i) (p i)).width) := by
  have a : Short (fun i : I => i.T.scheme.k) := (short_const 0).mono fun i => (i.h.single).le
  have p₁ := pair bit (pair (addr hp.of_exp) (pair (addr levels.short) (pair (addr a) (addr Case.spans.short.of_exp))))
  have p₂ : Short (fun i : I => i.A.pointer.width) := pair bit (pair (addr levels.short) (addr stations.short.of_exp))
  exact pair (vec h.spans p₁) (vec hj p₂)

include h hj hp in
theorem requests : Cost (fun i : I => (i.A.Requests (N i) (j i) (p i)).width) :=
  pack (parent.attached labels) (pack h.format (h.vector (h.stack (pair bit (h.orders hj hp)))))

include h hj hp in
theorem sweepCost : Cost (fun i : I => i.A.sweepCost (N i) (j i) (p i)) := by
  have tags := h.layer (((block_const 1).add h.bits.block).add h.bits.block)
  have graph := Long.row ((long_const 4).mul (h.neighbors.long.mul h.address))
  have aux : Cost (fun i : I => (Format.vec (N i).scheme.m (N i).header).width) := by
    refine h.format.mono fun i => ?_
    rw [Format.width_pair]
    exact Nat.le_add_left ..
  have orders := h.vector (h.stack (pair bit (h.orders hj hp)))
  have src : Cost (fun i : I => i.A.format.width) := parent.attached labels
  refine ((src.scale 4).add (((h.cost (graph.add tags)).add (aux.scale 4)).add (orders.scale 4))).mono fun i => ?_
  rw [Attachment.sweepCost, updateCost, Format.width_addr]

end Unification.OmegaNetworks.Compression.Rounds.Contraction.Case.Child
end

/-! # Transporting a ready border across an exact change of core -/

noncomputable section
namespace Unification.OmegaNetworks.Compression.Rounds.Contraction
open Assembly Packing Assembly.Attachment
open scoped Classical

variable {F : Type} [Field F] {D Y : Template F} {A : Attachment D} {x y : Wire}
  {k m u v z Δ C Δ' C' : ℕ} {L : BorderLimit F x y} {P P' : Bound}
  (X : A.Data x y u) (q : A.Query Y k m) (G : HostNet F X.L Y.scheme.h v)
  (old : A.Encloses q.old X.G X.Z) (fresh : Y.Encodes q.fresh G) (slot : X.T → Coloring.B k)
  (h : q.R.Moves old fresh slot) (ok : Relocation.WriteActive fresh q.active)
  (move : q.M.Agrees old.core.post.toPresentation fresh.post.toPresentation) (full : Y.full = true)

theorem moved_ready (hx : Ready A L z Δ C P X) (live : Nonempty G.V)
    (simple : Δ' ≤ 3 → ∀ e, G.src e ≠ G.dst e)
    (low : ∀ j, v ≤ fresh.post.toPresentation.borderWidth j)
    (stay : X.G.Preserves G) (hb : G.Bounded Δ' C' P'.load)
    (hw : (G.X : ℝ) ≤ P'.width) (hm : (G.mass : ℝ) ≤ P'.mass) :
    Ready (A.transport Y.sweep k) L z Δ' C' P' (q.apply h ok move full) where
  neutral := G.diagram.sweep_neutral
  live := live
  simple := simple
  span := q.floor h ok move full low
  parallel j := (hx.parallel j).trans (stay.parallelBits _ j)
  scale := hx.scale
  discount := hx.discount
  cap := hx.cap
  total := hx.total
  charge := hx.charge
  test := hx.test
  bounded := hb
  width := hw
  mass := hm

end Unification.OmegaNetworks.Compression.Rounds.Contraction
end

/-! # Control parameters for a reset with attached border -/

noncomputable section
namespace Unification.OmegaNetworks.Compression.Rounds.Contraction.Reset
open Packing Assembly
open scoped Classical

export BatchDescent.Restore (gain tolerance Slice)

variable {F : Type} {x y : Wire}

def indices (T : Template F) (Δ z B : ℕ) :=
  4 * (Template.Encodes.margin Δ) ^ 2 + 4 + T.scheme.h + Nat.clog 2 (1 + B ^ 3 * z)

def e (t B : ℕ) := Nat.clog 2 (gain t * B)
def copies (t B : ℕ) := B * gain t * B
def c (t z B : ℕ) := Nat.clog 2 (copies t B * z + 1)

abbrev meter (L : BorderLimit F x y) (t z B : ℕ) :=
  Template.Meter.bounded (c t z B) (1 / (L.denom : ℝ)) (1 / (2 : ℝ) ^ L.discount)

abbrev cap [Fintype F] (T : Template F) (t B : ℕ) :=
  History.Reset.overhead T.scheme (e t B) + T.scheme.ℓ * copies t B
abbrev book [Fintype F] (T : Template F) (u t z B : ℕ) :=
  History.Reset.Book.make T.scheme u (e t B) (cap T t B) T.order (Finset.range (B * z + 1))

variable [Field F] [Fintype F] {Y w : ℕ} (R : Rotor F Y w)
  (T : Template F) (L : BorderLimit F x y) (u t z Δ C B r : ℕ)

abbrev raw := T.reset R Δ C (T.scheme.h - r) (book T u t z B) (meter L t z B)
abbrev next := (raw R T L u t z Δ C B r).sweep

def slots {T : Template F} (A : Attachment T) (r : ℕ) := T.scheme.h - (T.scheme.h - r) + A.k

end Unification.OmegaNetworks.Compression.Rounds.Contraction.Reset
end

/-!
# Uniform widths over a changing working field

The base bounds the logarithm of the alphabet and the precision of
the physical counters. Only the cost of retaining old labels is
linear in the full input label length.
-/

noncomputable section
namespace Unification.OmegaNetworks.Compression.Rounds.Contraction.Reset
open Packing Assembly Coloring Case

variable {F : Type} [Field F] {Y w : ℕ} (R : Rotor F Y w) (Δ C t d B : ℕ)
local notation "I" => Case F 1 d B

abbrev child (i : I) := raw (R.extend i.F) i.T i.L i.u t i.z Δ C B i.r
abbrev shift (i : I) := History.Reset.Child.extra R Δ i.n
abbrev keyBits (i : I) := Nat.clog 2 (i.height + 1)
abbrev depth (i : I) := i.n + 8

theorem child_factor : Base (fun i : I => 2 ^ shift R Δ d B i) :=
  tiles.exp_add (base_const (2 ^ Nat.clog 2 (resetPositions R Δ)))

def degree (C Y : ℕ) := Nat.clog 2 (4 + terminalWidth C Y)

theorem child_degree (i : I) : (child R Δ C t d B i).scheme.d = degree C Y := by
  change History.Reset.Child.width C Y i.T.full = _
  rw [i.h.full]
  rfl

private theorem clog_mul (n z : ℕ) : Nat.clog 2 (n * z + 4) ≤ n + 4 + Nat.clog 2 (1 + z) := by
  apply (Nat.clog_le_iff_le_pow (by decide)).mpr
  rw [pow_add]
  calc
    _ ≤ (n + 4) * (1 + z) := by simp only [mul_add, add_mul, mul_one]; omega
    _ ≤ _ := Nat.mul_le_mul Nat.lt_two_pow_self.le (Nat.le_pow_clog (by decide) _)

theorem meter_bound : Base (fun i : I => (meter i.L t i.z B).count) := by
  have h : Base (fun i : I => c t i.z B) :=
    ((base_const (copies t B + 4)).add units).mono fun i =>
      (Nat.clog_mono_right _ (by omega : copies t B * i.z + 1 ≤ copies t B * i.z + 4)).trans (clog_mul ..)
  exact (base_const 3).mul h

theorem palette_bound : Base (fun i : I => (book i.T i.u t i.z B).d) := by
  refine ((base_const (B + 4)).add units).mono fun i => ?_
  simp only [book, History.Reset.Book.make, History.Reset.Book.lenBits, Finset.card_range]
  exact clog_mul B i.z

theorem overhead_bound : Base (fun i : I => History.Reset.overhead i.T.scheme (e t B)) := by
  have hl : Base (fun i : I => History.Dense.used i.T.scheme.ℓ) := by
    refine lengths.mono fun i => ?_
    exact Nat.clog_mono_right _ (by omega)
  have hk : Base (fun i : I => 1 + i.T.scheme.k) :=
    (base_const 1).mono fun i => by rw [i.h.single, Nat.add_zero]
  have hs : Base (fun i : I => Nat.clog 2 (Fintype.card i.F)) := by
    refine blocks.mono fun i => ?_
    rw [← Nat.card_eq_fintype_card]
    exact i.h.alphabet
  have he : Base (fun _ : I => 2 ^ (e t B)) := base_const _
  have hy := he.of_exp.add (base_const 1)
  have ht := (((he.add he).add (base_const 1)).pow 3).mul (base_const 8)
  have hh := (hy.add (he.mul (hk.add (spans.mul hy)))).add (ht.mul hs)
  refine (hh.add (he.mul hl)).mono fun i => ?_
  simp only [History.Reset.overhead, History.Reset.shapeWidth, History.Reset.tripleCost,
    History.Reset.Addr, Coloring.B, Fintype.card_sum, Fintype.card_fin]
  rfl

def added (i : I) := (History.Post.headerFmt (child R Δ C t d B i).scheme.d (e t B)
  (book i.T i.u t i.z B).d).width + History.Reset.overhead i.T.scheme (e t B)

theorem added_bound : Base (added R Δ C t d B) := by
  have one := (base_const 1 : Base (fun _ : I => _))
  have he : Base (fun _ : I => 2 ^ (e t B)) := base_const _
  have hd : Base (fun i : I => (child R Δ C t d B i).scheme.d) :=
    (base_const (degree C Y)).mono fun i => (child_degree R Δ C t d B i).le
  have hdr := one.add (he.mul ((palette_bound (F := F) t d B).add (one.add (one.add (hd.add he.of_exp)))))
  refine (hdr.add (overhead_bound t d B)).mono fun i => ?_
  simp only [added, History.Post.headerFmt, History.Post.field, Format.width_pair, Format.width_vec, Format.width_addr]
  rfl

theorem label_eq (i : I) :
    (child R Δ C t d B i).scheme.ℓ = added R Δ C t d B i + i.T.scheme.ℓ * copies t B := by
  change (History.Post.record _ _ _ (.addr _)).width = _
  simp only [added, book, History.Reset.Book.make, cap, History.Post.record, History.Post.headerFmt,
    Format.width_pair, Format.width_addr, add_assoc]

theorem bits_bound : Short (fun i : I => (child R Δ C t d B i).scheme.ℓ) :=
  ((added_bound R Δ C t d B).short.add (Case.bits.mul (short_const (copies t B)))).mono
    (fun i => (label_eq R Δ C t d B i).le)

theorem child_bound : Case.Child (child R Δ C t d B) (shift R Δ d B) := by
  refine ⟨fun _ => Nat.sub_le .., fun _ => le_rfl, (child_factor R Δ d B).short, fun _ => rfl,
    short_const (2 ^ e t B), ?_, bits_bound R Δ C t d B, (meter_bound t d B).short⟩
  exact (short_const (2 ^ degree C Y)).mono fun i => (congrArg (2^·) (child_degree R Δ C t d B i)).le

end Unification.OmegaNetworks.Compression.Rounds.Contraction.Reset
end

/-!
# Precision for a reset with two kinds of charge

The exterior and the incidence history have different denominators.
Their product clears both denominators, uniformly over all states.
-/

noncomputable section
namespace Unification.OmegaNetworks.Compression.Rounds.Contraction.Reset
open Assembly Packing
open scoped Classical

variable {F : Type} [Field F] {x y : Wire} {T : Template F}
    {A : Attachment T} {L : BorderLimit F x y} {P : Bound} {p : Prices F}
    {r u z payload d B K H Δ C : ℕ} {σ : ℝ}

def denominator (L : BorderLimit F x y) := L.denom * 2 ^ L.discount

omit [Field F] in
theorem limits (T : Template F) (Δ z B : ℕ) :
    let b := indices T Δ z B
    4 * (Template.Encodes.margin Δ) ^ 2 < 2 ^ b ∧ 6 * 2 ^ T.scheme.h < 2 ^ b ∧ B ^ 3 * z < 2 ^ b := by
  dsimp only
  unfold indices
  constructor
  · exact (by omega : _ ≤ 4 * (Template.Encodes.margin Δ) ^ 2 + 4 + T.scheme.h+
      Nat.clog 2 (1 + B ^ 3 * z)).trans_lt Nat.lt_two_pow_self
  constructor
  · calc
      _ < 2 ^ 3 * 2 ^ T.scheme.h := Nat.mul_lt_mul_of_pos_right (by decide) (by positivity)
      _ ≤ _ := by rw [← pow_add]; exact Nat.pow_le_pow_right (by decide) (by omega)
  · exact (Nat.lt_add_one _).trans_le (by
      rw [add_comm (B ^ 3 * z)]
      exact (Nat.le_pow_clog (by decide) _).trans (Nat.pow_le_pow_right (by decide) (Nat.le_add_left ..)))

variable (h : Input A L P p r 1 u u z payload d B K H σ)
    (q : (frame A L u z payload Δ C P).state)

include h in
theorem integer (v : q.val.G.V) (i : Cell T.scheme.h) :
    ∃ n : Coloring.B (indices T Δ z B), q.val.G.load v i * denominator L = n.val := by
  let G := q.val.G
  let c := (v, i)
  have Hq := q.property.1
  have hm : G.mass ≤ q.val.L.cap := by
    rw [Hq.cap]
    exact Nat.cast_le.mp (Hq.mass.trans (le_trans (le_add_of_nonneg_right
      (mul_nonneg (by norm_num) h.width)) h.history))
  choose f _ hf using Hq.charge
  let park := ∑ j, if G.park j = c then f j else 0
  have hp : push G.park q.val.L.charge c = (park : ℝ) := by
    simp only [park, Nat.cast_sum, Nat.cast_ite, Nat.cast_zero, push, hf]
  let n := (G.tetherLoad c + Packing.degree G.pair c * u) * denominator L + park * 2 ^ L.discount + G.past c * L.denom
  have he : G.load v i * denominator L = (n : ℝ) := by
    rw [HostNet.load, hp, HostNet.rate, ite_eq_left hm, Hq.scale, Hq.discount]
    simp only [n, c, denominator, Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
    have hpos : (L.denom : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr h.denom.ne'
    field_simp
  have hn : n ≤ B ^ 3 * z := by
    have hd : denominator L ≤ B * B := Nat.mul_le_mul h.scale h.discount
    apply (Nat.cast_le (α := ℝ)).mp
    rw [← he]
    calc
      _ ≤ ((B : ℝ) * z) * (B * B : ℕ) := mul_le_mul ((Hq.bounded.2.2 v i).trans h.ceiling)
        (Nat.cast_le.mpr hd) (by positivity) (by positivity)
      _ = _ := by push_cast; ring
  exact ⟨⟨n, hn.trans_lt (limits T Δ z B).2.2⟩, he⟩

end Unification.OmegaNetworks.Compression.Rounds.Contraction.Reset
end

/-! # Electing a reset at the current physical load bound -/

noncomputable section
namespace Unification.OmegaNetworks.Compression.Rounds.Contraction.Reset
open Assembly Packing
open scoped Classical

variable {F : Type} [Field F] {x y : Wire} {T : Template F}
    {A : Attachment T} {L : BorderLimit F x y} {P : Bound} {p : Prices F}
    {r u z payload d B K H Δ C Y w t : ℕ} {σ : ℝ}
    (h : Input A L P p r 1 u u z payload d B K H σ) (s : Slice Δ Y w t)
    (hC : Δ ≤ C) (hk : 2 ^ t ≤ K) (q : (frame A L u z payload Δ C P).state)
local notation "a" => (T.scheme.h - r)
local notation "W" => ((2 : ℝ) ^ t * P.load)
local notation "g" => Template.Encodes.margin Δ

include h in
private theorem positive : 0 < P.load :=
  (Nat.cast_pos.mpr (h.zpos.trans_le h.vpos)).trans_le h.load

include h in
private theorem normalized (x : ℝ) (hb : x ≤ P.load) : x / W ≤ 1 / (2 : ℝ) ^ t := by
  have := positive h
  rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul, mul_comm x]
  exact mul_le_mul_of_nonneg_left hb (by positivity)

include h in
theorem unit (_s : Slice Δ Y w t) : (u : ℝ) / W ≤ 1 / (2 : ℝ) ^ t := normalized h u h.load

include h hk in
theorem slack : W * (Fintype.card q.val.G.V * 2 ^ a : ℕ) ≤ σ := by
  have hv : Fintype.card q.val.G.V ≤ 2 ^ T.scheme.m := by
    simpa using Fintype.card_le_of_injective _ q.val.q.core.post.host.injective
  have := positive h
  apply le_of_mul_le_mul_right _ (show (0 : ℝ) < 2 ^ r by positivity)
  apply le_trans _ h.slack
  push_cast
  rw [mul_assoc, mul_assoc (Fintype.card q.val.G.V : ℝ), ← pow_add, Nat.sub_add_cancel h.group, pow_add]
  gcongr
  · exact_mod_cast hk
  · exact_mod_cast hv

include h hC s hk in
theorem ok : Template.Encodes.Fits (G := q.val.G) a t Δ C g (denominator L)
    (Nat.clog 2 (T.scheme.h + 1)) (indices T Δ z B) W (tolerance Δ Y) where
  corePos := by have := s.core; omega
  full := hC
  late hf := by rw [h.full] at hf; cases hf
  gap := by
    have := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp (hk.trans h.room)
    have := h.group
    omega
  depth := Nat.le_pow_clog (by decide : 1 < 2) _
  integer := integer h q
  denominator := Nat.mul_pos h.denom (Nat.two_pow_pos _)
  width := h.zpos.trans_le h.vpos
  margin := by unfold Template.Encodes.margin; have := s.core; positivity
  widthLimit := (limits T Δ z B).1
  weightLimit := (limits T Δ z B).2.1
  capacity := mul_pos (by positivity) (positive h)
  bound v i := normalized h _ (q.property.1.bounded.2.2 v i)
  cdeg := q.property.1.bounded.1
  ndeg := q.property.1.bounded.2.1
  small := s.small

abbrev poll := q.val.q.core.elected (ok h s hC hk q) s.enough s.space (unit h s)
abbrev board := History.Reset.electedBoard q.val.q.core (ok h s hC hk q) s.enough s.space (unit h s)

theorem fits (R : Rotor F Y w) {c : ℝ} (hc : 1 ≤ c) (cost : (Fintype.card R.E : ℝ) ≤ c * Y * w) :
    (poll h s hC hk q).Fits R c where
  upper := hC
  full := q.property.1.bounded.2.1
  nonneg := zero_le_one.trans hc
  cost := cost
  small := by
    change (Detour.steps (terminalWidth Δ Y) : ℝ) * tolerance Δ Y ≤ 1
    unfold tolerance
    rw [mul_one_div, div_le_one (by positivity)]
    exact le_add_of_nonneg_right zero_le_one

end Unification.OmegaNetworks.Compression.Rounds.Contraction.Reset
end

/-! # Linear propagation of label lengths under an attached reset -/

noncomputable section
namespace Unification.OmegaNetworks.Compression.Rounds.Contraction.Reset
open Packing Assembly Coloring Case

variable {F : Type} [Field F] {Y w : ℕ} (R : Rotor F Y w) (Δ C t d B : ℕ)
local notation "I" => Case F 1 d B
local notation "Z" => child R Δ C t d B

abbrev swept (i : I) := (Z i).sweep
abbrev seats (i : I) := slots i.A i.r
abbrev target (i : I) := i.A.shrink (swept R Δ C t d B i) (seats d B i) (copies t B)

theorem swept_bound : Case.Child (swept R Δ C t d B) (shift R Δ d B) := by
  obtain ⟨ha, hm, hg, hk, he, hd, hb, hc⟩ := child_bound R Δ C t d B
  exact ⟨ha, hm, hg, hk, he, hd, hb, hc⟩

theorem seats_bound : Base (fun i : I => 2 ^ seats d B i) := tiles.exp_add stations

private def overhead (i : I) :=
  2 * added R Δ C t d B i + 2 ^ seats d B i *
    (1 + i.A.k + 2 ^ (i.A.spanBits (Z i)) * (2 + (Z i).scheme.d + seats d B i + i.A.spanBits (Z i)))

private theorem overhead_base : Base (overhead R Δ C t d B) := by
  have spans : Base (fun i : I => 2 ^ i.A.spanBits (Z i)) :=
    Width.expMax ports (base_const (2 ^ e t B))
  have slots := seats_bound (F := F) d B
  have hd : Base (fun i : I => (Z i).scheme.d) :=
    (base_const (degree C Y)).mono fun i => (child_degree R Δ C t d B i).le
  have len := (((base_const 2).add hd).add slots.of_exp).add spans.of_exp
  exact ((base_const 2).mul (added_bound R Δ C t d B)).add
    (slots.mul (((base_const 1).add stations.of_exp).add (spans.mul len)))

theorem labels_bound : ∃ J, ∀ i : I,
    (Z i).scheme.ℓ + (target R Δ C t d B i).ℓ ≤ J * (i.T.scheme.ℓ + i.A.ℓ) + i.base ^ J := by
  obtain ⟨k, hk⟩ := (overhead_base R Δ C t d B).bound
  let J := max (2 * copies t B) k
  refine ⟨J, fun i => ?_⟩
  have hg : (target R Δ C t d B i).ℓ = (Z i).scheme.ℓ + copies t B * i.A.ℓ+
      2 ^ seats d B i * (1 + i.A.k + 2 ^ (i.A.spanBits (Z i)) * (2 + (Z i).scheme.d + seats d B i + i.A.spanBits (Z i))) :=
    i.A.short_width _ _ _
  calc
    _ = (2 * copies t B * i.T.scheme.ℓ + copies t B * i.A.ℓ) + overhead R Δ C t d B i := by
      rw [hg, label_eq]
      unfold overhead
      ring
    _ ≤ J * (i.T.scheme.ℓ + i.A.ℓ) + i.base ^ J := by
      have he := i.base_two
      have hc : 2 * copies t B ≤ J := le_max_left _ _
      rw [mul_add]
      exact Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_right _ hc) (Nat.mul_le_mul_right _ (by omega)))
        ((hk i).trans (Nat.pow_le_pow_right (by omega) (le_max_right _ _)))

end Unification.OmegaNetworks.Compression.Rounds.Contraction.Reset
end

/-! # Comparing old and new host names without storing them at every block -/

noncomputable section
namespace Unification.OmegaNetworks.Compression.Rounds.Contraction.Case.Child
open Coloring Assembly Width Attachment

variable {κ : Type} [Field κ] {b d B : ℕ} {N : (i : Case κ b d B) → Template i.F}
  {δ j p : Case κ b d B → ℕ} (h : Child N δ) (hj : Short (fun i => 2 ^ j i)) (hp : Short (fun i => 2 ^ p i))
local notation "I" => Case κ b d B

include h hj in
theorem depth : Short (fun i : I => 2 ^ (Attachment.depth (N i) (j i))) :=
  (expMax h.spans hj).exp_add (short_const (2 ^ 1))

include h hp in
private theorem aliases : Short (fun i : I => (Alias.Output i.T.scheme.d (N i).scheme.d (p i)).width) :=
  vec hp (vec Case.slots.short (vec h.neighbors (vec hp bit)))

def incoming (i : I) := 2 ^ i.T.scheme.d * i.m + 2 ^ i.height * i.A.ℓ

def packet (N : (i : I) → Template i.F) (j p : I → ℕ) (i : I) :=
  Inspect.Packet i.m i.T.scheme.d (p i) (N i).scheme.h (i.A.bundle (N i) (j i) (p i))

include h hj hp

private theorem ticket_bound : Short (fun i : I => (i.A.ticket (N i) (j i) (p i)).width) :=
  pair (addr h.bits) (pair bit (h.orders hj hp))

theorem bundle_bound : Short (fun i : I => (i.A.bundle (N i) (j i) (p i)).width) :=
  pair (h.ticket_bound hj hp) (vec (h.depth hj) (addr labels))

theorem review : Short (fun i : I => (i.A.Review (N i) (j i) (p i)).width) :=
  pair (h.aliases hp) (pair (h.bundle_bound hj hp) (vec h.neighbors (h.bundle_bound hj hp)))

theorem rebuildWidth : Short (fun i : I => i.A.rebuildWidth (N i) (j i) (p i)) :=
  (h.review hj hp).add (h.transport hj)

theorem packet_bound : Row (fun i : I => (packet N j p i).width) := by
  have host : Row (fun i : I => (Format.addr i.m).width) := Long.row (addr hosts)
  exact pack (many hp host) (pack (many hp (many Case.slots.short host)) (h.stack (h.bundle_bound hj hp)))

theorem inputs : Cost (fun i : I => (i.A.Inputs (N i) (j i) (p i)).width) := by
  have ask := vec (h.depth hj) (pair (addr hp.of_exp) (addr levels.short))
  have fresh := h.bank (h.stack (pair (h.ticket_bound hj hp) ask))
  exact pack (parent.bank (parent.stack (addr labels))) fresh

private theorem receive_bound : Cost (fun i : I => Receive.cost i.m i.T.scheme.d i.height i.A.ℓ
    (N i).scheme.m (N i).scheme.d (N i).scheme.h (p i) (Attachment.depth (N i) (j i))
    (i.A.ticket (N i) (j i) (p i)) (incoming i) (i.p.fee (i.m + i.T.scheme.d) (incoming i))) := by
  have hd : Short (fun i : I => 2 ^ i.T.scheme.d) := Case.slots.short
  have hw : Row (fun i : I => incoming i) := (Long.row (hd.long.mul hosts)).add labels.block.blocks
  have send := parent.gather hd hw
  have rx := h.bank (h.packet_bound hj hp)
  have work := ((((block_const 100).add levels.short.block).add hp.block).add (h.depth hj).block).add labels.block
  have tail := h.cost ((labels.block.blocks.left hp.block).add (Block.blocks (work.pow 100)))
  exact send.add (((((h.inputs hj hp).add rx).add (hw.expand hd.block)).add tail).scale 500)

private theorem inspect_bound : Cost (fun i : I => Inspect.cost i.m i.T.scheme.d (N i).scheme.m
    (N i).scheme.d (p i) (N i).scheme.h (i.A.bundle (N i) (j i) (p i)) (packet N j p i).width
    (i.p.fee ((N i).scheme.m + (N i).scheme.d) (packet N j p i).width)) := by
  have hd : Short (fun i : I => 2 ^ i.T.scheme.d) := Case.slots.short
  have cv : Row (fun i : I => (Format.addr i.m).width) := Long.row (addr hosts)
  have hw := h.packet_bound hj hp
  have pre := (h.gather h.neighbors hw).add ((h.bank hw).scale 56)
  have rx := h.vector (many h.neighbors hw)
  have query := h.vector (pack (many hp (many hd cv)) (many h.neighbors (many hp cv)))
  have result := h.vector (h.aliases hp).long.row
  have out := h.vector (h.stack (h.review hj hp))
  have work := ((((long_const 100).add hosts).add hd.long).add h.neighbors.long).add hp.long
  exact ((((pre.add (rx.scale 32)).add (query.scale 8)).add (result.scale 4)).add (out.scale 8)).add
    ((h.cost (Long.row (work.pow 100))).scale 4)

theorem rebuildCost : Cost (fun i : I => i.A.rebuildCost (N i) (j i) (p i)
    (incoming i) (i.p.fee (i.m + i.T.scheme.d) (incoming i)) (packet N j p i).width
    (i.p.fee ((N i).scheme.m + (N i).scheme.d) (packet N j p i).width)) := by
  have req := h.requests hj hp
  have query := (req.add ((h.inputs hj hp).scale 34)).scale 4
  have run := (query.add (h.receive_bound hj hp)).add (h.inspect_bound hj hp)
  have print := h.cost (h.layer ((block_const 1).add (h.rebuildWidth hj hp).block))
  exact (((req.scale 24).add (h.format.scale 8)).add run).add print

end Unification.OmegaNetworks.Compression.Rounds.Contraction.Case.Child
end

/-! # Physical and label bounds after a reset with a retained border -/

noncomputable section
namespace Unification.OmegaNetworks.Compression.Rounds.Contraction.Reset
open Assembly Packing
open scoped Classical

variable {F : Type} [Field F] {x y : Wire} {T : Template F}
    {A : Attachment T} {L : BorderLimit F x y} {P : Bound} {p : Prices F}
    {r u z payload d B K H Δ C Y w t : ℕ} {σ κ : ℝ}
    (h : Input A L P p r 1 u u z payload d B K H σ) (s : Slice Δ Y w t)
    (hC : Δ ≤ C) (hk : 2 ^ t ≤ K) (q : (frame A L u z payload Δ C P).state)
local notation "a" => (T.scheme.h - r)
local notation "W" => ((2 : ℝ) ^ t * P.load)
local notation "U" => poll h s hC hk q

include h in
theorem charged : History.Reset.Charged q.val.q.core.post T.order z T.scheme.ℓ := by
  intro j hj
  refine Nat.mul_le_mul (History.Dense.used_le.mpr (Fin.isLt _)) ?_
  let G := q.val.G
  change z ≤ G.past j + G.tetherLoad j + Packing.degree G.pair j * u
  change 0 < G.tetherLoad j + Packing.degree G.pair j * u at hj
  by_cases hd : 0 < Packing.degree G.pair j
  · have ht := h.vpos.trans (Nat.le_mul_of_pos_left u hd)
    omega
  have ht : 0 < G.tetherLoad j := by rw [show Packing.degree G.pair j = 0 by omega, zero_mul, add_zero] at hj; exact hj
  have witness : ∃ i, G.far i = j := by
    let _ : DecidableEq (G.V × Cell T.scheme.h) := Classical.typeDecidableEq _
    unfold HostNet.tetherLoad exterior at ht
    rcases Nat.add_pos_iff_pos_or_pos.mp ht with hx|hy
    · obtain ⟨i, hi⟩ := (Fintype.card_pos_iff.mp hx).some
      exact ⟨.inl i, hi⟩
    · obtain ⟨i, hi⟩ := (Fintype.card_pos_iff.mp hy).some
      exact ⟨.inr i, hi⟩
  obtain ⟨i, rfl⟩ := witness
  have hb := (q.property.1.parallel i).trans (G.parallel_le_tether i)
  omega

theorem gain_eq : 89 * W = gain t * P.load := by
  simp only [gain, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, mul_assoc]

include h in
theorem gain_le : 89 * W ≤ (gain t * B : ℕ) * (z : ℝ) := by
  rw [gain_eq, Nat.cast_mul, mul_assoc]
  exact mul_le_mul_of_nonneg_left h.ceiling (by positivity)

variable [NeZero Y] [NeZero w] (R : Rotor F Y w) (hc : 1 ≤ κ)
    (cost : (Fintype.card R.E : ℝ) ≤ κ * Y * w)
local notation "hf" => fits h s hC hk q R hc cost
local notation "Q" => History.Reset.Setup.result U R hf
local notation "G" => History.Reset.Setup.graph U R hf

theorem estimates :
    (∀ x y, (G).diagram.eval x y = q.val.G.diagram.eval x y) ∧
    (G).Bounded 3 (3 + terminalWidth C Y) (gain t * P.load) ∧
    ((G).X : ℝ) ≤ 2 * resetWidth κ w * P.width + 2 * resetWidth κ w * (L.total + σ) ∧
    q.val.G.Preserves G ∧ ((G).mass : ℝ) ≤ P.mass + 2 * P.width := by
  obtain ⟨eval, _, bounds, width, preserve, mass, _⟩ := (U).bounds R hf (slack h hk q)
  refine ⟨eval, ?_, ?_, preserve, ?_⟩
  · rw [← gain_eq]; exact bounds
  · have hσ : 0 ≤ σ := by
      have hp : 0 ≤ P.load := (Nat.cast_nonneg _).trans h.load
      exact nonneg_of_mul_nonneg_left (le_trans (by positivity) h.slack) (by positivity)
    have hr : 0 ≤ resetWidth κ w := by unfold resetWidth; positivity
    refine width.trans ?_
    calc
      _ ≤ resetWidth κ w * (2 * σ + 2 * P.width + 2 * L.total) :=
        mul_le_mul_of_nonneg_left (add_le_add
          (add_le_add (by linarith only [hσ]) (mul_le_mul_of_nonneg_left q.property.1.width (by norm_num)))
          (mul_le_mul_of_nonneg_left q.property.1.total (by norm_num))) hr
      _ = _ := by ring
  · rw [mass, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
    exact add_le_add q.property.1.mass (mul_le_mul_of_nonneg_left q.property.1.width (by norm_num))

theorem mass : (G).mass ≤ q.val.L.cap := by
  rw [q.property.1.cap]
  exact Nat.cast_le.mp ((estimates h s hC hk q R hc cost).2.2.2.2.trans h.history)

theorem room (v : Cell a × (Q).vertex) :
    Fintype.card (History.Reset.Visible q.val.q.core.post Q v) ≤ 2 ^ (e t B) :=
  (History.Reset.seats_fit q.val.q.core.post Q v h.zpos h.vpos q.property.1.span (gain_le h)).2.2.trans
    (Nat.le_pow_clog (by decide) _)

theorem valid : (meter L t z B).Valid G :=
  valid_of_charge h q (gain t) G (mass h s hC hk q R hc cost)
    (estimates h s hC hk q R hc cost).2.1.2.2

variable [Fintype F]
local notation "b" => book T u t z B
local notation "N" => raw R T L u t z Δ C B r

theorem ready (S : History.Reset.Allocation q.val.q.core.post Q (N).scheme)
    (nav : Coloring.B (N).scheme.m → Coloring.B (N).scheme.d → Coloring.B (N).scheme.m)
    (hop : ∀ (i : (Q).Survivors) j,
      let host := History.Reset.Allocation.endHost (q := Q)
      nav (S.host (host i j)) (S.index (host i j) (host i (!j))) = S.host (host i (!j))) :
    (b).Ready S nav := by
  have hd : 2 ^ q.val.L.discount * (gain t * B) ≤ copies t B := by
    rw [q.property.1.discount, copies, mul_assoc]
    exact Nat.mul_le_mul_right _ h.discount
  apply (b).ready S nav _ hop ((U).result_simple R hf) q.property.1.neutral
    (charged h q) h.zpos h.vpos q.property.1.span (mass h s hC hk q R hc cost) (gain_le h)
    (Nat.le_pow_clog (by decide) _) (Nat.add_le_add_left (Nat.mul_le_mul_left _ hd) _)
  intro j
  exact History.Reset.Book.represent T.scheme u (e t B) (cap T t B) T.order (Finset.range (B * z + 1))
    (Finset.mem_range.mpr (Nat.lt_succ_of_le (size_bound h q j)))

end Unification.OmegaNetworks.Compression.Rounds.Contraction.Reset
end
