-- SPDX-License-Identifier: Apache-2.0
-- Adapted to the local network namespace and list estimates.
import Unification.OmegaNetworks.HardReorder
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card

/-!
# Emission of a terminal configuration

Reindex the species into equally sized chunks, retain the selector and
motion wires inside each diagram, then pad and route the resulting
bundles on a common block host.
-/

noncomputable section
namespace Unification.OmegaNetworks.Rounds.Input.FinalBounds
open Sphere Surface Finset
open SphereScale (Scales chunks budget q)
open Sphere.Layout (Key Sharing Alphabet Place item)
open scoped Classical

variable {F Z X : Type} [Field F] {x y : Wire} {H D T b d g r t ℓ m : ℕ} {W : ℝ}
  {P : Input F x y H D T (d * b) g W} {Y : Alphabet P.Occupied}

section Chunked
variable {z : Stage F (chunks ℓ D * r) (chunks ℓ D * t) Z P.Occupied P.grid.Seam X}
  {A : Key.Source Y x y z} (h : P.FinalBounds A ℓ m) (sc : Scales g ℓ D T m b d)

abbrev geometry : (Key.share z A).Geo P (Sharing.allocation g ℓ) where
  site := Function.Embedding.subtype _
  near e := ⟨(h.near e).1.symm, (h.near e).2⟩
  count v := (h.positions v).trans sc.room_le
  chunks := sc.chunks_le
  degree := (Sharing.Geo.Raw.slots_fit sc le_rfl).2.2
  frozen := P.fixed (z := z)
  left := h.left
  right := h.right

omit [Field F] in
theorem raw (ht : chunks ℓ D * t = d) :
    (geometry h sc).Raw ℓ m b d z.scene.level
      (fun i => thinStation (item z.scene.cell i)) (fun k => k.isLeft) := by
  have hex (i : Place z.scene.cell) : (Key.share z A).exteriorLoad i = P.exterior A i := by
    unfold Sharing.exteriorLoad exterior
    congr!
  refine ⟨?_, h.seams, h.seamEnergy, h.energy, h.collected, h.collectors, ?_, ?_,
    h.light, h.heavy, h.aux, h.residue, ?_, ?_, ?_, ?_⟩
  · simpa only [Occupied, Fintype.card_coe] using P.occupied
  · simpa only [hex] using h.extMax
  · simpa only [hex] using h.extSquare
  · exact fun v => (Key.card_filter _ _).trans (h.keys v)
  · apply Key.width_le
    · intro i
      refine (h.selector i).trans (div_le_div_of_nonneg_right ?_ (by positivity))
      exact_mod_cast (Nat.le_mul_of_pos_right (d * b) sc.apos).trans sc.lower
    · intro j hj
      rw [ht]
      exact sc.hidden_width j (h.hidden j hj)
  · rintro (v | j) hj
    · exact h.selector v
    · contradiction
  · intro i hi j hj
    have hh := hi.2 _ (Key.mem_filter.mp hj)
    cases j <;> exact hh

end Chunked

variable {z : Stage F r t Z P.Occupied P.grid.Seam X} {A : Key.Source Y x y z}

abbrev profileType {E V : Type} [Fintype E] [Fintype V] {M r t : ℕ}
    (C : V → Surface.Cell F (M * r) (M * t) Z E X) (e : E → ℕ) :
    Fintype (Layout.Profile C e) := inferInstance

theorem emit (h : P.FinalBounds A ℓ m) (sc : Scales g ℓ D T m b d)
    {r' t' a u : ℕ} (hr : r = chunks ℓ D * r') (ht : t = chunks ℓ D * t')
    (ha : r = d * b) (hb : t = d) (hD : D = 2 ^ a) (hu : 0 < u)
    (hu' : u * D ^ (terminalExponent g ℓ) ≤ T) :
    ∃ (I : Type) (_ : Fintype I) (Q : I → LocalTerm F x y H u) (c : I → F),
      Fintype.card I ≤ P.termsBound ℓ m ∧
      (∀ x y, ∑ i, c i * (Q i).diagram.eval x y = ∑ j, z.value m (A.init x y j)) ∧
      ∀ i, Concentrated P (Q i) (terminalExponent g ℓ) a ℓ := by
  subst r t
  have hD' : 4 ≤ D := le_trans (by decide) sc.bound
  let G := geometry h sc
  have hraw := raw h sc hb
  have hc := hraw.budgets sc ha hb rfl le_rfl a
  let I := Layout.Profile z.scene.cell z.scene.level
  refine ⟨I, profileType _ _, fun p => G.output hD hD' p m hu, Layout.Profile.sign,
    hraw.term_count sc rfl h.positions, ?_, ?_⟩
  · intro x y
    have he := G.sum_output hD hD' (e := z.scene.level) m hu x y
    refine he.trans ?_
    have ht := Key.sum_stack Y (chunks ℓ D * t') z.hidden (A.init x y) (z.scene.value m)
    refine Eq.trans ?_ (ht.trans ?_)
    · exact sum_congr (by ext; simp) (fun _ _ => rfl)
    · exact sum_congr (by ext; simp) (fun _ _ => rfl)
  · exact fun p => G.concentrated hD hD' hc p m hu le_rfl hu'

end Unification.OmegaNetworks.Rounds.Input.FinalBounds
end

/-! # The terminal diagrams of a local expansion -/

noncomputable section
namespace Unification.OmegaNetworks.Rounds.Input

open Sphere Surface SphereScale Finset
open scoped Classical

variable {F K : Type} [Field F] [Field K] [Algebra K F] {x y : Wire}
  {h D T b d g m ℓ : ℕ} {W : ℝ} (P : Input F x y h D T (d * b) g W)
  (p : P.Tools K ℓ m) (sc : Scales g ℓ D T m b d)

theorem final_bounds (s : P.Occupied → Routing.Private.Shape (probes ℓ D) b d)
    (z : P.Configuration p)
    (hz : (P.plant p s).Reach m (2 * g) (SphereScale.energy ℓ D (d * b)) (D ^ 5) z)
    (hs : z.Stopped) : P.FinalBounds (P.shared p s hz sc.Rpos) ℓ m := by
  let A := P.shared p s hz sc.Rpos
  have hlarge : 100 ≤ budget g := (by have := budget_large g; omega)
  have hW : 0 ≤ W := le_trans (by positivity) P.occupied
  have hb : P.FinalBounds A ℓ m := by
    refine P.reached_bounds p s sc hz hs A (fun _ => rfl) (fun _ => rfl)
      (fun i => P.draw_collector p s hz (.inl i)) (fun i => P.draw_collector p s hz (.inr i))
      ?_ ?_ (P.selector_le p sc)
    · intro i _
      have he : P.drawLoad p s hz i ≤ 100 * D * T := by exact_mod_cast P.draw_max p s hz i
      exact he.trans (by gcongr)
    · have he := P.draw_fixed_squares p s hz
      refine le_trans ?_ (show W * T ≤ budget g * W * T by
        gcongr
        exact le_mul_of_one_le_left hW (by exact_mod_cast (show 1 ≤ budget g by omega)))
      refine le_trans (le_of_eq ?_) he
      let e : {i : Layout.Place z.scene.cell // P.fixed i} ≃
          {i : Layout.Place z.scene.cell // (Layout.item z.scene.cell i).label.role = .collector} :=
        Equiv.refl _
      exact Fintype.sum_equiv e (fun i => (P.exterior A i.val : ℝ) ^ 2)
        (fun i => (P.drawLoad p s hz i.val : ℝ) ^ 2) (fun _ => rfl)
  exact hb

include sc in
theorem terminal {a : ℕ} (hD : D = 2 ^ a) {u : ℕ} (hu : 0 < u)
    (hu' : u * D ^ (terminalExponent g ℓ) ≤ T) :
    ∀ s (z : P.Configuration p),
      (P.plant p s).Reach m (2 * g) (SphereScale.energy ℓ D (d * b)) (D ^ 5) z →
      z.Valid (D ^ 5) → z.Stopped → P.Emitted p z u (terminalExponent g ℓ) a := by
  intro s z hz _ hs
  have hb := P.final_bounds p sc s z hz hs
  obtain ⟨j, hj⟩ := sc.divides
  have hdb : d * b = chunks ℓ D * (j * b) := by rw [hj, mul_assoc]
  exact hb.emit sc hdb hj rfl rfl hD hu hu'

end Unification.OmegaNetworks.Rounds.Input
end

/-! # Uniform local concentration from the sphere price -/

noncomputable section
namespace Unification.OmegaNetworks.Rounds

open Filter

/-- The host bound is chosen before the subdivision, the field threshold
before the scale, and the packet width before the diagram. -/
theorem local_law {k : Type} [Field k] [Finite k]
    (sync : Prices.SharedPrice (AlgebraicClosure k)) (ℓ : ℕ) : LocalLaw k ℓ := by
  intro g _
  refine ⟨Input.terminalExponent g ℓ, ?_⟩
  filter_upwards [eventually_ge_atTop (2 * SphereScale.budget g)] with a ha
  let D := 2 ^ a
  have hD : 2 * SphereScale.budget g ≤ D := ha.trans Nat.lt_two_pow_self.le
  obtain ⟨K, _, _, _, p, l, b, _, _, hc⟩ := SphereScale.choose (ℓ := ℓ) k sync hD
  obtain ⟨A, hA⟩ := SphereScale.stack g ℓ D (p ^ l) b
  refine ⟨A, K, inferInstance, inferInstance, inferInstance, ?_⟩
  filter_upwards [hc] with T hT
  obtain ⟨d, sc, hK⟩ := hT
  refine ⟨d * b, sc.Rpos, sc.smallR, ?_⟩
  intro F _ _ _ hF u hu hu' x y h W P
  have : CharP F p := charP_of_injective_algebraMap' K p
  obtain ⟨kit⟩ := P.tools_exist sc hK
  exact hA sc F K p l rfl hF P kit u _ a (P.terminal kit sc rfl hu hu')

end Unification.OmegaNetworks.Rounds
end

noncomputable section
namespace Unification.OmegaNetworks.Sphere.Surface.Local
open Finset Function
open scoped Classical

variable {V : Type} [Fintype V]

/-- A symmetric family of closed neighborhoods has a coloring
with one color per possible neighbor. -/
theorem distinguish (B : V → Finset V) (d : ℕ) (hd : ∀ i, (B i).card ≤ d)
    (sym : ∀ i j, j ∈ B i → i ∈ B j) :
    ∃ color : V → Fin (d + 1), ∀ i j, j ∈ B i → color i = color j → i = j := by
  have h (s : Finset V) : ∃ color : V → Fin (d + 1),
      ∀ i ∈ s, ∀ j ∈ s, j ∈ B i → color i = color j → i = j := by
    induction s using Finset.induction_on with
    | empty => exact ⟨fun _ => 0, by simp⟩
    | @insert a s ha ih =>
      obtain ⟨f, hf⟩ := ih
      have bound : ((B a).image f).card < (univ : Finset (Fin (d + 1))).card := by
        rw [card_univ, Fintype.card_fin]
        exact Nat.lt_succ_of_le (card_image_le.trans (hd a))
      obtain ⟨c, _, hc⟩ := exists_mem_notMem_of_card_lt_card bound
      refine ⟨update f a c, fun i hi j hj hm h => ?_⟩
      by_cases h₁ : i = a
      · subst i
        by_contra ne
        rw [update_self, update_of_ne (Ne.symm ne)] at h
        exact hc (h.symm ▸ mem_image_of_mem f hm)
      by_cases h₂ : j = a
      · subst j
        rw [update_self, update_of_ne h₁] at h
        exact (hc (h ▸ mem_image_of_mem f (sym i a hm))).elim
      rw [update_of_ne h₁, update_of_ne h₂] at h
      exact hf i ((mem_insert.mp hi).resolve_left h₁) j ((mem_insert.mp hj).resolve_left h₂) hm h
  obtain ⟨f, hf⟩ := h univ
  exact ⟨f, fun i j => hf i (mem_univ i) j (mem_univ j)⟩

end Unification.OmegaNetworks.Sphere.Surface.Local

namespace Unification.OmegaNetworks.Assembly.Neighborhood
open Coloring Finset
open scoped Classical
variable {m d : ℕ} (g : B m → B d → B m)

def ball (r : ℕ) (x : B m) := univ.image (expand r g x)

theorem mem_ball (r : ℕ) (x y : B m) : y ∈ ball g r x ↔ Reach g r x y := by
  simp only [ball, mem_image, mem_univ, true_and, mem]

theorem card_ball (r : ℕ) (x : B m) : (ball g r x).card ≤ 2 ^ ((d + 1) * r) := by
  exact card_image_le.trans_eq (by simp)

theorem color (r : ℕ) (hg : ∀ i j, g i j ≠ i → ∃ l, g (g i j) l = i) :
    ∃ c : B m → Fin (2 ^ ((d + 1) * r) + 1), ∀ i j, Reach g r i j → c i = c j → i = j := by
  have h := Sphere.Surface.Local.distinguish (ball g r) _ (card_ball g r)
    (fun i j h => (mem_ball _ _ _ _).mpr (((mem_ball _ _ _ _).mp h).symm hg))
  simpa only [mem_ball] using h

theorem Reach.join {g : B m → B d → B m} {x y z : B m} {r t : ℕ}
    (h : Reach g r x y) (h' : Reach g t y z) : Reach g (r + t) x z := by
  induction r generalizing x with
  | zero => simpa [show x = y from h] using h'
  | succ r ih =>
    obtain ⟨u, hx, hu⟩ := h
    rw [Nat.succ_add]
    exact ⟨u, hx, ih hu⟩

end Unification.OmegaNetworks.Assembly.Neighborhood
end

section
/-!
# Local coordinates on a host shared by independent networks

An occupied vertex is a host position and a block number. Different
blocks never share a seam. Colors distinguish the bounded neighborhood
of each host position independently of the number of blocks.
-/

namespace Unification.OmegaNetworks.Sphere.Surface.Local

open Coloring Assembly

structure Atlas (V E : Type) (m d h : ℕ) where
  coord : V ↪ B m × B h
  graph : B m → B d → B m
  reciprocal : ∀ i j, graph i j ≠ i → ∃ l, graph (graph i j) l = i
  src : E → V
  dst : E → V
  links : Function.Injective (fun i => (src i, dst i))
  adjacent : ∀ i, (coord (src i)).2 = (coord (dst i)).2 ∧
    ∃ j, graph (coord (src i)).1 j = (coord (dst i)).1

variable {V E : Type} {m d h q R : ℕ}

namespace Atlas

variable (a : Atlas V E m d h)

def near (R : ℕ) (x y : V) : Prop :=
  (a.coord x).2 = (a.coord y).2 ∧ Neighborhood.Reach a.graph R (a.coord x).1 (a.coord y).1

theorem near.refl (R : ℕ) (x : V) : a.near R x x :=
  ⟨rfl, Neighborhood.Reach.refl _ _ _⟩

theorem near_edge (i : E) : a.near 1 (a.src i) (a.dst i) :=
  ⟨(a.adjacent i).1, _, .inr (a.adjacent i).2, rfl⟩

variable {a} {x y z : V} {r s : ℕ}

theorem near.symm (e : a.near r x y) : a.near r y x :=
  ⟨e.1.symm, e.2.symm a.reciprocal⟩

theorem near.join (e : a.near r x y) (f : a.near s y z) : a.near (r + s) x z :=
  ⟨e.1.trans f.1, e.2.join f.2⟩

theorem near.mono (e : a.near r x y) (h : r ≤ s) : a.near s x y := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
  exact e.join (.refl a k y)

end Atlas

structure Palette (a : Atlas V E m d h) (R q : ℕ) where
  color : B m → Fin q
  valid : ∀ x y, Neighborhood.Reach a.graph R x y → color x = color y → x = y

theorem Atlas.palette (a : Atlas V E m d h) (R : ℕ) :
    Nonempty (Palette a R (2 ^ ((d + 1) * R) + 1)) := by
  obtain ⟨c, h⟩ := Neighborhood.color a.graph R a.reciprocal
  exact ⟨c, h⟩

namespace Palette
variable {a : Atlas V E m d h} (c : Palette a R q)

def mark (v : V) := c.color (a.coord v).1

def edge (i : E) := (c.mark (a.src i), c.mark (a.dst i))

theorem distinguish {x y : V} (h : a.near R x y) (e : c.mark x = c.mark y) : x = y :=
  a.coord.injective (Prod.ext (c.valid _ _ h.2 e) h.1)

theorem injective_at {x u v : V} {r : ℕ} (h : r + r ≤ R)
    (hu : a.near r x u) (hv : a.near r x v) (e : c.mark u = c.mark v) : u = v :=
  c.distinguish ((hu.symm.join hv).mono h) e

end Palette
end Unification.OmegaNetworks.Sphere.Surface.Local
end

/-!
# A unique coloring certified by local predecessor checks

At each host the choice of a fresh color depends only on colors
at smaller neighboring addresses. Uniqueness avoids a multiplicity
factor when the certificate is summed in positive characteristic.
-/

noncomputable section
namespace Unification.OmegaNetworks.Assembly.Neighborhood

open Finset Coloring

variable {m d q : ℕ}

private theorem free (f : B q → Option (B (q + 1))) : ∃ c, ∀ j, f j ≠ some c := by
  let v j := (f j).getD 0
  have bound : (univ.image v).card < (univ : Finset (B (q + 1))).card := by
    apply card_image_le.trans_lt
    simp [pow_succ]
  obtain ⟨c, _, h⟩ := exists_mem_notMem_of_card_lt_card bound
  refine ⟨c, fun j e => h (mem_image.mpr ⟨j, mem_univ _, ?_⟩)⟩
  simp only [v, e, Option.getD_some]

def choose (f : B q → Option (B (q + 1))) : B (q + 1) := (free f).choose

abbrev paletteSize (d r : ℕ) := 2 ^ ((d + 1) * r + 1)

variable (g : B m → B d → B m) (r : ℕ)

def tone (i : B m) : Fin (paletteSize d r) :=
  choose fun j => if _h : expand r g i j < i then some (tone (expand r g i j)) else none
termination_by i.val

def correct (t : B m → Fin (paletteSize d r)) (i : B m) : Prop :=
  t i = choose fun j => if expand r g i j < i then some (t (expand r g i j)) else none

theorem tone_correct (i : B m) : correct g r (tone g r) i := by
  unfold correct
  conv_lhs => rw [tone]
  rfl

theorem correct_iff (t : B m → Fin (paletteSize d r)) :
    (∀ i, correct g r t i) ↔ t = tone g r := by
  constructor
  · intro h
    funext i
    induction i using WellFoundedLT.induction with
    | ind i ih =>
      rw [show t i = _ from h i, show tone g r i = _ from tone_correct g r i]
      congr 1
      funext j
      split_ifs with he
      · rw [ih _ he]
      · rfl
  · rintro rfl; exact tone_correct g r

theorem tone_separates (reciprocal : ∀ i j, g i j ≠ i → ∃ k, g (g i j) k = i) (i j : B m)
    (edge : Reach g r i j) (he : tone g r i = tone g r j) : i = j := by
  have diff (i j : B m) (h : Reach g r i j) (lt : j < i) : tone g r i ≠ tone g r j := by
    obtain ⟨k, hk⟩ := mem.mpr h
    let f l := if expand r g i l < i then some (tone g r (expand r g i l)) else none
    intro eq
    have bad := (free f).choose_spec k
    change f k ≠ some (choose f) at bad
    apply bad
    rw [show choose f = tone g r i from (tone_correct g r i).symm, eq]
    simp [f, hk, lt]
  rcases lt_trichotomy i j with h|h|h
  · exact (diff j i (edge.symm reciprocal) h he.symm).elim
  · exact h
  · exact (diff i j edge h he).elim

end Unification.OmegaNetworks.Assembly.Neighborhood
end

/-! # Preparing the local checks of a guessed host coloring -/

noncomputable section
namespace Unification.OmegaNetworks.Assembly.Neighborhood
open Coloring
variable {m q d t : ℕ} (F : Type) [Field F]

abbrev Colors (m q : ℕ) := Format.vec m (.addr (q + 1))
abbrev Entry (q : ℕ) := Format.pair .bit (.addr (q + 1))
abbrev Check (q : ℕ) := Format.vec q (Entry q)
abbrev Checks (m q : ℕ) := Format.vec m (Check q)

def previous (x : (Rows m q).obj × (Colors m q).obj) : (Checks m q).obj :=
  fun i j => (decide (x.1 i j < x.1 i 0), x.2 (x.1 i j))

private theorem cheap_previous (hm : m ≤ t) (hq : 2 ^ q ≤ t) :
    Cheap F m t (.pair (Rows m q) (Colors m q)) (Checks m q) previous 22 := by
  let A := Format.pair (Rows m q) (Colors m q)
  have hq' : q + 1 ≤ t := Nat.lt_two_pow_self.trans_le hq
  have hw : A.width ≤ 2 ^ m * (100 + t) ^ 3 := by
    simp only [A, Rows, Colors, Format.width_pair, Format.width_vec, Format.width_addr, ← mul_add]
    rw [Format.width_addr]
    refine Nat.mul_le_mul_left _ ((Nat.add_le_add (Nat.mul_le_mul hq hm) hq').trans ?_)
    ring_nf; omega
  have base := Cheap.id F hw
  have col (i : B q) := base.fst.comp (column F hm hq i)
  have get := Cheap.lookup F m t (.addr (q + 1)) hm (by rw [Format.width_addr]; exact hq')
  have lt : Cheap F 0 t (.pair (.addr m) (.addr m)) .bit (fun z => decide (z.1 < z.2)) 3 := by
    refine ⟨_, numeric_lt F m, ?_⟩
    rw [Format.width_pair, Format.width_addr, Format.width_bit]
    ring_nf; omega
  have bit (i : B q) : Cheap F m t A (.vec m (Entry q)) (fun x j => previous x j i) 16 := by
    have read := (base.snd.pair (col i)).comp get
    have test := ((col i).pair (col 0)).zip.comp (Cheap.map _ fun _ => lt)
    exact (test.pair read).zip.mono (by decide)
  have all := Cheap.share _ bit hq
  let B := Format.vec q (.vec m (Entry q))
  have bounds : (Checks m q).width ≤ 2 ^ m * (100 + t) ^ 3 := by
    simp only [Checks, Check, Entry, Format.width_vec, Format.width_pair]
    rw [Format.width_bit, Format.width_addr]
    apply Nat.mul_le_mul_left
    refine (Nat.mul_le_mul hq (Nat.add_le_add_left hq' 1)).trans ?_
    ring_nf; omega
  have hb : B.width = (Checks m q).width := by simp only [B, Checks, Check, Format.width_vec]; ring
  have flip : Cheap F m t B (Checks m q) (fun a i j => a j i) 4 :=
    Cheap.project F (hb.le.trans bounds) bounds (fun z => (z.2.1, z.1, z.2.2)) (fun _ _ => rfl)
  exact (all.comp flip).mono (by decide)

def prepareColor (r : ℕ) (x : (Rows m d).obj × (Colors m ((d + 1) * r)).obj) :=
  previous (expand r x.1, x.2)

theorem cheap_color (m d r : ℕ) (hr : 0 < r) :
    Cheap F m (m + 2 ^ ((d + 1) * r)) (.pair (Rows m d) (Colors m ((d + 1) * r)))
      (Checks m ((d + 1) * r)) (prepareColor r) 210 := by
  let q := (d + 1) * r
  let t := m + 2 ^ q
  have hm : m ≤ t := Nat.le_add_right _ _
  have hq : 2 ^ q ≤ t := Nat.le_add_left _ _
  have hd : 2 ^ d ≤ t := (Nat.pow_le_pow_right (by decide) (show d ≤ q from
    (Nat.le_succ d).trans (Nat.le_mul_of_pos_right _ hr))).trans hq
  have hw : (Format.pair (Rows m d) (Colors m q)).width ≤ 2 ^ m * (100 + t) ^ 3 := by
    simp only [Rows, Colors, Format.width_pair, Format.width_vec, Format.width_addr, ← mul_add]
    rw [Format.width_addr]
    refine Nat.mul_le_mul_left _ ((Nat.add_le_add (Nat.mul_le_mul hd hm) (Nat.lt_two_pow_self.trans_le hq)).trans ?_)
    ring_nf; omega
  have base := Cheap.id F hw
  have h := ((base.fst.comp (cheap F m d r hr)).pair base.snd).comp (cheap_previous F hm hq)
  exact h.mono (by decide)

end Unification.OmegaNetworks.Assembly.Neighborhood
end

/-! # An exact host-coloring network with no high-arity labels -/

noncomputable section
namespace Unification.OmegaNetworks.Assembly.Neighborhood
open Coloring Finset
open scoped Classical

variable {F : Type} [Field F] {u m d q r : ℕ} {L : Set (Table F)}

private def colorOf (a : (Check q).obj) : (Format.addr (q + 1)).obj := (a 0).2

private def weight (a : (Check q).obj) : F :=
  if colorOf a = choose (fun i => if (a i).1 then some (a i).2 else none) then 1 else 0

private theorem weight_spec (g : (Rows m d).obj) (t : (Colors m ((d + 1) * r)).obj) (i : B m) :
    weight (F := F) (prepareColor r (g, t) i) = if correct g r t i then 1 else 0 := by
  by_cases h : correct g r t i
  · rw [ite_eq_left h, weight, ite_eq_left]
    simp only [colorOf, prepareColor, previous, origin, decide_eq_true_eq]
    exact h
  · rw [ite_eq_right h, weight, ite_eq_right]
    simp only [colorOf, prepareColor, previous, origin, decide_eq_true_eq]
    exact h

private theorem weights (g : (Rows m d).obj) (t : (Colors m ((d + 1) * r)).obj) :
    ∏ i, weight (F := F) (prepareColor r (g, t) i) = if t = tone g r then 1 else 0 := by
  simp only [weight_spec (F := F) g t]
  by_cases h : t = tone g r
  · simp [h, tone_correct]
  rw [ite_eq_right h, ← correct_iff] at *
  push Not at h
  obtain ⟨i, hi⟩ := h
  exact prod_eq_zero (mem_univ i) (ite_eq_right hi)

private theorem small {A B : Format} (hu : 3 ≤ u) (f : A.obj → B.obj → F) :
    Kernel F u L A B f (32 * 2 ^ (A.width + B.width)) := by
  intro a b i j
  obtain ⟨v, h, hv⟩ := Net.dense a b (fun x y => f (view A i x) (view B j y))
  obtain ⟨s, hs, h⟩ := h.includeWide (L := L) hu
  have ha := (Fintype.card_congr i).trans (card_slots a)
  have hb := (Fintype.card_congr j).trans (card_slots b)
  exact ⟨s, by rw [← ha, ← hb] at hv; unfold Format.width; omega, h⟩

private theorem small_action {A B : Format} (hu : 3 ≤ u) (f : A.obj → B.obj) (w : A.obj → F) :
    Action F u L A B f w (32 * 2 ^ (A.width + B.width)) := small hu _

private theorem collapse {A C : Format} (hu : 3 ≤ u) (f : A.obj → C.obj)
    {a : (A.pair C).obj → C.obj} {w : (A.pair C).obj → F} {n : ℕ}
    (h : Action F u L (A.pair C) C a w n)
    (ha : ∀ x y, a (x, y) = y) (hw : ∀ x y, w (x, y) = if y = f x then 1 else 0) :
    Map F u L A C f (n + 4 * C.width) := by
  let _ := Fintype.ofFinite C.obj
  have hs := Kernel.sum_hidden hu h
  simp only [ha, hw, sum_ite_eq', mem_univ, ite_true] at hs
  simpa only [Map, eq_comm] using hs

def paintCost (m d r : ℕ) :=
  let q := (d + 1) * r
  4 * (2 ^ m * (100 + (m + 2 ^ q)) ^ 210) + 2 ^ m * (32 * 2 ^ ((Check q).width + q + 1)) + 4 * (Colors m q).width

/-- Only the host count, not the number of blocks, multiplies the
long-address work. Invalid colorings have weight zero. -/
theorem paint (m d r : ℕ) (hr : 0 < r) (hu : 3 ≤ u) :
    Map F u L (Rows m d) (Colors m ((d + 1) * r)) (fun g => tone g r) (paintCost m d r) := by
  let q := (d + 1) * r
  let A := Rows m d
  let C := Colors m q
  let D := Format.addr (q + 1)
  let B := Check q
  obtain ⟨n, h, hn⟩ := cheap_color F m d r hr
  have step : Action F u L B D colorOf weight (32 * 2 ^ (B.width + q + 1)) := by
    rw [Nat.add_assoc, ← show D.width = q + 1 from Format.width_addr _]
    exact small_action hu _ _
  have cells := Action.vec (A := B) (B := D) (fun _ : Coloring.B m => colorOf)
    (fun _ => weight) (fun _ => step)
  have both := cells.pre (Map.circuit (L := L) hu h)

  have size : 4 * n + 2 ^ m * (32 * 2 ^ (B.width + q + 1)) + 4 * C.width ≤ paintCost m d r := by
    unfold paintCost; dsimp only [B, C, q]; omega
  apply Map.mono (collapse (A := A) (C := C) hu (fun g => tone g r) both ?_ ?_) size
  · intro g t
    funext i
    simp only [Function.comp_apply, colorOf, prepareColor, previous, origin]
  · intro g t
    simp only [Function.comp_apply, weights]
    by_cases h : t = tone g r
    · rw [ite_eq_left h, ite_eq_left h]
    · rw [ite_eq_right h, ite_eq_right h]

end Unification.OmegaNetworks.Assembly.Neighborhood
end

/-! # Naming occupied vertices and their incident seams by local colors -/

noncomputable section
namespace Unification.OmegaNetworks.Sphere.Surface.Local

open Finset
open scoped Classical
variable {V E : Type} {m d h q R U : ℕ} {a : Atlas V E m d h}

def Atlas.touches (a : Atlas V E m d h) (U : ℕ) (v : V) (i : E) :=
  a.near U v (a.src i) ∨ a.near U v (a.dst i)

theorem Atlas.touches.near {v : V} {i : E} (h : a.touches U v i) :
    a.near (U + 1) v (a.src i) ∧ a.near (U + 1) v (a.dst i) := by
  rcases h with h | h
  · exact ⟨h.mono (by omega), h.join (a.near_edge i)⟩
  · exact ⟨h.join (a.near_edge i).symm, h.mono (by omega)⟩

variable [Fintype V] [Fintype E]

private def names {B : Type} (f : V → B) (p : V → Prop) := (univ.filter p).image f

private theorem mem_names {B : Type} {f : V → B} {p : V → Prop} {b : B} :
    b ∈ names f p ↔ ∃ x, p x ∧ f x = b := by simp [names]

private def address {B : Type} (f : V → B) (p : V → Prop) : ↥(names f p) ↪ V where
  toFun i := (mem_names.mp i.property).choose
  inj' i j h := Subtype.ext ((mem_names.mp i.property).choose_spec.2.symm.trans
    ((congrArg f h).trans (mem_names.mp j.property).choose_spec.2))

private theorem addr_spec {B : Type} (f : V → B) (p : V → Prop) (i : names f p) :
    p (address f p i) ∧ f (address f p i) = i.val := (mem_names.mp i.property).choose_spec

namespace Palette

variable (c : Palette a R q) (U : ℕ) (v : V)

def vertices := names c.mark (a.near U v)
def labels := names c.edge (a.touches U v)
def vertex : ↥(c.vertices U v) ↪ V := address c.mark (a.near U v)
def seam : ↥(c.labels U v) ↪ E := address c.edge (a.touches U v)

def center : c.vertices U v := ⟨c.mark v, mem_names.mpr ⟨v, .refl _ _ _, rfl⟩⟩

omit [Fintype E] in
theorem vertex_spec (j : c.vertices U v) :
    a.near U v (c.vertex U v j) ∧ c.mark (c.vertex U v j) = j.val := addr_spec _ _ j

omit [Fintype V] in
theorem seam_spec (j : c.labels U v) :
    a.touches U v (c.seam U v j) ∧ c.edge (c.seam U v j) = j.val := addr_spec _ _ j

variable {U v} (hr : 2 * U + 2 ≤ R)
include hr

omit [Fintype E] in
theorem center_eq : c.vertex U v (c.center U v) = v :=
  c.injective_at (by omega) (c.vertex_spec ..).1 (.refl _ _ _) (c.vertex_spec ..).2

omit [Fintype E] in
theorem vertex_range {w : V} : w ∈ Set.range (c.vertex U v) ↔ a.near U v w := by
  constructor
  · rintro ⟨i, rfl⟩; exact (c.vertex_spec ..).1
  · intro hw
    let j : c.vertices U v := ⟨c.mark w, mem_names.mpr ⟨w, hw, rfl⟩⟩
    exact ⟨j, c.injective_at (by omega) (c.vertex_spec ..).1 hw (c.vertex_spec ..).2⟩

omit [Fintype V] in
theorem seam_range {i : E} : i ∈ Set.range (c.seam U v) ↔ a.touches U v i := by
  constructor
  · rintro ⟨j, rfl⟩; exact (c.seam_spec ..).1
  · intro hi
    let j : c.labels U v := ⟨c.edge i, mem_names.mpr ⟨i, hi, rfl⟩⟩
    obtain ⟨hj, he⟩ := c.seam_spec U v j
    refine ⟨j, a.links (Prod.ext ?_ ?_)⟩
    · exact c.injective_at (by omega) hj.near.1 hi.near.1 (congrArg Prod.fst he)
    · exact c.injective_at (by omega) hj.near.2 hi.near.2 (congrArg Prod.snd he)

/-- Initiators of the same color have no shared vertex or incident seam. -/
theorem separate {w : V} (hn : v ≠ w) (he : c.mark v = c.mark w) :
    Disjoint (Set.range (c.vertex U v)) (Set.range (c.vertex U w)) ∧
      Disjoint (Set.range (c.seam U v)) (Set.range (c.seam U w)) := by
  have no (z : V) (h : a.near (U + 1) v z) (k : a.near (U + 1) w z) : False :=
    hn (c.distinguish ((h.join k.symm).mono (by omega)) he)
  refine ⟨Set.disjoint_left.mpr (fun z h k => ?_), Set.disjoint_left.mpr (fun j h k => ?_)⟩
  · exact no z (((c.vertex_range hr).mp h).mono (by omega)) (((c.vertex_range hr).mp k).mono (by omega))
  · exact no _ ((c.seam_range hr).mp h).near.1 ((c.seam_range hr).mp k).near.1

end Palette
end Unification.OmegaNetworks.Sphere.Surface.Local
end

/-! # Restricting the motion data to a colored neighborhood -/

noncomputable section
namespace Unification.OmegaNetworks.Sphere.Surface.Local

open Finset
open scoped Classical
variable {F V E K N T X J L : Type} {r t m d h q R U g : ℕ}
  {a : Atlas V E m d h}

structure Incident (G : Record F r t V E K N) (a : Atlas V E m d h) : Prop where
  loopless : ∀ e, a.src e ≠ a.dst e
  endpoints : ∀ v e, e ∈ (G.ports v).map Prod.fst ↔ a.src e = v ∨ a.dst e = v

theorem Matches.incident {G : Record F r t V E K N} {ref : Reference J L N V E T X}
    {β : V ⊕ ℕ → K} {s : Stage F r t T V E X} (h : Matches ref.world β s G)
    (hl : s.Layout a.src a.dst g) : Incident G a := by
  refine ⟨hl.loopless, fun v e => ?_⟩
  have he := h.ports v
  change s.ports v = (G.ports v).map id at he
  rw [List.map_id] at he
  rw [← he]
  exact hl.incident v e

namespace Palette

variable [Fintype V] [Fintype E] (c : Palette a R q) (U : ℕ) (v : V)

abbrev Region (F : Type) (r t : ℕ) (K N : Type) :=
  Record F r t ↥(c.vertices U v) ↥(c.labels U v) K N

def localPorts (l : List (E × F)) : List (↥(c.labels U v) × F) :=
  l.filterMap (fun y => if h : c.edge y.1 ∈ c.labels U v then some (⟨c.edge y.1, h⟩, y.2) else none)

def extract (G : Record F r t V E K N) : c.Region U v F r t K N where
  rows i := G.rows (c.vertex U v i)
  ports i := c.localPorts U v (G.ports (c.vertex U v i))
  level i := G.level (c.seam U v i)
  footprint i := G.footprint (c.vertex U v i)

variable {U v} (hr : 2 * U + 2 ≤ R)
include hr

omit [Fintype V] in
private theorem ports_eq (l : List (E × F)) (hl : ∀ x ∈ l, a.touches U v x.1) :
    (c.localPorts U v l).map (Prod.map (c.seam U v) id) = l := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    obtain ⟨i, hi⟩ := (c.seam_range hr).mpr (hl x (by simp))
    have e : c.edge x.1 = i.val := by rw [← hi, (c.seam_spec U v i).2]
    rw [localPorts, List.filterMap_cons]
    simp only [e, i.property, ↓reduceDIte, List.map_cons]
    change (c.seam U v i, x.2) :: (c.localPorts U v l).map _ = x :: l
    rw [hi, ih (fun y hy => hl y (.tail _ hy))]

variable {G : Record F r t V E K N}

theorem view (hl : Incident G a) : View G (c.vertex U v) (c.seam U v) (c.extract U v G) := by
  refine ⟨fun _ => rfl, fun i => ?_, fun _ => rfl, fun _ => rfl⟩
  symm
  apply c.ports_eq hr
  intro x hx
  have near := (c.vertex_spec U v i).1
  rcases (hl.endpoints _ _).mp (List.mem_map_of_mem hx) with e|e
  · exact .inl (e.symm ▸ near)
  · exact .inr (e.symm ▸ near)

theorem covers (hl : Incident G a) : Covers (c.extract U v G).ports (c.center U v) U := by
  let f := c.vertex U v
  let k := c.seam U v
  let H := c.extract U v G
  have e := c.view hr (v := v) hl
  have go (n b : ℕ) (i : c.vertices U v) (hb : b + n ≤ U) (hi : a.near b v (f i)) :
      Covers H.ports i n := by
    induction n generalizing b i with
    | zero => trivial
    | succ n ih =>
      intro x hx
      have h' : (k x.1, x.2) ∈ G.ports (f i) := by
        rw [e.ports]
        exact List.mem_map.mpr ⟨x, hx, rfl⟩
      obtain ⟨w, ne, edge, other⟩ : ∃ w, w ≠ f i ∧ a.near 1 (f i) w ∧
          k x.1 ∈ (G.ports w).map Prod.fst := by
        let j := k x.1
        rcases (hl.endpoints _ _).mp (List.mem_map.mpr ⟨_, h', rfl⟩) with hp|hp
        · rw [← hp]
          exact ⟨a.dst j, (hl.loopless j).symm, a.near_edge j, (hl.endpoints _ _).mpr (.inr rfl)⟩
        · rw [← hp]
          exact ⟨a.src j, hl.loopless j, (a.near_edge j).symm, (hl.endpoints _ _).mpr (.inl rfl)⟩
      obtain ⟨i', he⟩ := (c.vertex_range hr).mpr ((hi.join edge).mono (by omega : b + 1 ≤ U))
      subst w
      rw [e.ports] at other
      obtain ⟨_, hmem, he⟩ := List.mem_map.mp other
      obtain ⟨⟨u, y⟩, hmem', rfl⟩ := List.mem_map.mp hmem
      have hsame := k.injective he
      subst u
      exact ⟨i', y, fun eq => ne (congrArg f eq), hmem', ih (b + 1) i' (by omega) (hi.join edge)⟩
  exact go U 0 (c.center U v) (by omega) (by unfold f; rw [c.center_eq hr]; exact .refl a 0 v)

end Palette
end Unification.OmegaNetworks.Sphere.Surface.Local
end

/-!
# A deterministic wave lookup on colored regions

The complete input to the local kernel is a panel indexed by host
colors and ordered pairs of colors. A panel does not contain the
ambient graph or the interpretation of its local names.
-/

noncomputable section
namespace Unification.OmegaNetworks.Sphere.Surface.Local

open scoped Classical
variable {F V E X T J L K N : Type} {m d h q R U r t n : ℕ}

structure Panel (F : Type) (r t q U : ℕ) (K N : Type) where
  vertices : Finset (Fin q)
  edges : Finset (Fin q × Fin q)
  center : vertices
  input : Record F r t vertices edges K N
  pos : F
  fresh : Fin (U + 1) → K

namespace Panel

variable (a : Panel F r t q U K N)

def key (j : ℕ) := a.fresh ⟨min j U, by omega⟩
def safe := Covers a.input.ports a.center U

variable [Field F] [Fintype F] (p l g H M D : ℕ) [ExpChar F p] (hF : M * (2 * D + 1) < Fintype.card F)

def action : Script F r t a.vertices a.edges K N :=
  if e : a.safe then (a.input.run p l g H U M D hF a.center a.pos a.key e).choose
    else Script.pure a.input

theorem spec (e : a.safe) :
    let s := a.action p l g H M D hF
    s.Ordered a.key 0 U ∧ s.Runs a.input (p ^ l) g H U M D a.center a.pos ∧
      Fintype.card s.I ≤ breadth (p ^ l) g H M D (Nat.card F + 1) ^ ((U + 1) * (M + 1)) := by
  rw [action, dite_eq_left e]
  exact (a.input.run p l g H U M D hF a.center a.pos a.key e).choose_spec

abbrev Kernel (F : Type) (r t q : ℕ) (K N : Type) :=
  Σ (v : Finset (Fin q)) (e : Finset (Fin q × Fin q)), Script F r t v e K N

def kernel : Kernel F r t q K N :=
  ⟨a.vertices, a.edges, a.action p l g H M D hF⟩

end Panel

namespace Palette
variable [Fintype V] [Fintype E] {a : Atlas V E m d h} (c : Palette a R q)

def panel (U : ℕ) (G : Record F r t V E K N) (v : V) (z : F) (ν : ℕ → K) : Panel F r t q U K N :=
  ⟨c.vertices U v, c.labels U v, c.center U v, c.extract U v G, z, fun i => ν i.val⟩

variable [Field F] [Fintype F] (hr : 2 * U + 2 ≤ R) (G : Record F r t V E K N) (hG : Incident G a)
  (ref : Reference J L N V E T X) (p l g H M D : ℕ) [ExpChar F p]
  (hF : M * (2 * D + 1) < Fintype.card F) (v : Fin n ↪ V) (z : Fin n → F) (ν : V → ℕ → K)

def wave (i : Fin n) : Command F r t T V E X K N (p ^ l) g H U M D ref.key where
  vertices := c.vertices U (v i)
  edges := c.labels U (v i)
  ref := ref.region (c.vertex U (v i)) (c.seam U (v i))
  shared := rfl
  input := c.extract U (v i) G
  action := (c.panel U G (v i) (z i) (ν (v i))).action p l g H M D hF
  start := c.center U (v i)
  pos := z i
  runs := ((c.panel U G (v i) (z i) (ν (v i))).spec p l g H M D hF (c.covers hr hG)).2.1

local notation "C" => c.wave hr G hG ref p l g H M D hF v z ν

theorem prepared (color : ∀ i j, c.mark (v i) = c.mark (v j)) : Wave.Prepared C G ref :=
  ⟨⟨fun i j h => (c.separate hr (v.injective.ne h) (color i j)).1,
    fun i j h => (c.separate hr (v.injective.ne h) (color i j)).2⟩,
    rfl, fun _ => rfl, fun _ => rfl, fun i => c.view hr (v := v i) hG⟩

theorem wave_target (i : Fin n) : (C i).target = (v i, z i) := by
  exact Prod.ext (c.center_eq hr) rfl

theorem wave_ordered (i : Fin n) : (C i).action.Ordered (ν (v i)) 0 U := by
  have hh := ((c.panel U G (v i) (z i) (ν (v i))).spec p l g H M D hF (c.covers hr hG)).1
  intro j
  obtain ⟨bound, h⟩ := hh j
  refine ⟨bound, fun k => ?_⟩
  rw [zero_add] at bound
  have hk : k.val ≤ U := k.isLt.le.trans bound
  have e := h k
  simp only [Panel.key, panel, zero_add, min_eq_left hk] at e
  rw [zero_add]
  exact e

theorem wave_bound (i : Fin n) : Fintype.card (C i).action.I ≤
    breadth (p ^ l) g H M D (Nat.card F + 1) ^ ((U + 1) * (M + 1)) :=
  ((c.panel U G (v i) (z i) (ν (v i))).spec p l g H M D hF (c.covers hr hG)).2.2

/-- Includes the index type, multiplicities, coefficients, output
records and allocation order. Equal panels have identical kernels. -/
theorem wave_kernel (i : Fin n) :
    (⟨c.vertices U (v i), c.labels U (v i), (C i).action⟩ : Panel.Kernel F r t q K N) =
      (c.panel U G (v i) (z i) (ν (v i))).kernel p l g H M D hF := rfl

end Palette
end Unification.OmegaNetworks.Sphere.Surface.Local
end

/-!
# Installing the expansion as one network

An installation consists of an initialization map, a sequence of
weighted transitions and a terminal evaluator. The inequalities
separate the short-control cost per allocated seat from the cost
of handling the terminal payload and the original exterior.
-/

noncomputable section
namespace Unification.OmegaNetworks.Rounds
open Filter Assembly

variable {δ : ℝ} {p : Design δ} {M : ℕ}
variable {K : Type} [Field K] {x y : Wire}

structure Installation (k : Val x → Val y → K) (d : ℕ) where
  u : ℕ
  hu : 3 ≤ u
  labels : Finset (Table K)
  start : Snapshot.{1} K (copies x d) (copies y d)
  stop : Snapshot.{1} K (copies x d) (copies y d)
  first : start.state
  scalar : K
  exactPower : (fun x y => scalar * start.eval first x y) = power k d
  m₁ : ℕ
  m₂ : ℕ
  m₃ : ℕ
  init : Map K u labels (.wire (.pair (copies x d) (copies y d))) start.port
    (fun q => start.encode first q.1 q.2) m₁
  run : Transforms K u labels start stop m₂
  finish : Finishes K u labels stop m₃

def Installation.cost {k : Val x → Val y → K} {d : ℕ} (A : Installation k d) :=
  A.m₁ + (A.m₂ + A.m₃) + 4 * (d * wd y) + 1

theorem Installation.labeled {k : Val x → Val y → K} {d : ℕ} (A : Installation k d)
    {B : ℕ} (h : A.labels.card ≤ B) :
    ∃ s ≤ A.cost, Labeled (power k d) B s A.u := by
  obtain ⟨s, hs, hw⟩ := Finishes.start A.hu A.first A.init (A.run.finish A.finish)
  have sc : Wide K A.u A.labels .unit .unit (fun _ _ => A.scalar) 1 :=
    .table _ _ _ (Nat.zero_le _) (.inl (by decide))
  have net := ((hw.par sc).pre (.unit' _)).post (.unit' _)
  rw [wd_copies] at hs
  refine ⟨s + 1, Nat.add_le_add_right hs _, A.labels, h, ?_⟩
  rw [← A.exactPower]
  simpa only [mul_comm] using net

variable (v : Levels p M)

def Levels.work (m e : ℕ) (h a : ℝ) (c : ℕ) : ℝ :=
  (p.overhead ^ v.j * v.allocation m : ℕ) * h ^ (c * a) + v.finalBudget m + (v.batch * e : ℕ)

/-- Cost and arity required of the explicit implementation. The
logarithmic slack must also pay for reading the input and closing
the output of the sequence of transformations. -/
def Levels.Installed (n m c : ℕ) (a : ℝ) (k : Val x → Val y → K) : Prop :=
  let h : ℝ := Nat.clog 2 n
  let τ := a * δ / 6
  ∃ I : Installation k v.batch, I.labels.card ≤ Shaving.dictionary n ∧
    (I.cost : ℝ) ≤ h ^ τ * v.work m (wd x + wd y) h a c ∧
    (I.u : ℝ) ≤ h ^ τ * (p.D * (v.finalWidth : ℝ))

private theorem costs {n m c T₀ : ℕ} {a b ξ : ℝ} (ha : 0 < a) (hd : 0 < δ)
    (small : (p.groupRate + c + 1 : ℕ) * a ≤ b)
    (hv : v.Suits n T₀ a b ξ) (hcost : v.Costs n m a b (a * δ / 6))
    (large : 3 ≤ (Nat.clog 2 n : ℝ) ^ (a * δ / 6))
    {e : ℕ} (he : (e : ℝ) ≤ m * (Nat.clog 2 n : ℝ) ^ (-(2 * a))) :
    let h : ℝ := Nat.clog 2 n
    h ^ (a * δ / 6) * v.work m e h a c ≤ m * (v.batch : ℝ) * h ^ (-((1 - δ) * a)) ∧
      h ^ (a * δ / 6) * (p.D * (v.finalWidth : ℝ)) ≤ h ^ (b + (1 + δ) * a) := by
  let h : ℝ := Nat.clog 2 n
  let τ := a * δ / 6
  have hτ : 0 < τ := by unfold τ; positivity
  have hh : 1 ≤ h := hv.2.1.le
  have hh' : 0 < h := zero_lt_one.trans_le hh
  let X := (m : ℝ) * (v.batch : ℝ) * h ^ (-a + τ)
  have hx : 0 ≤ X := by unfold X; positivity
  have hS : (2 : ℝ) ^ v.blocks * h ^ b ≤ v.batch := by
    unfold Levels.batch
    push_cast
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_right hv.2.2.2.2.1 (by positivity)
  obtain ⟨_, hctrl, hterm, hwidth⟩ := hcost
  have control : (p.overhead ^ v.j * v.allocation m : ℕ) * h ^ (c * a) ≤ X := calc
    _ ≤ (m : ℝ) * (2 : ℝ) ^ v.blocks * h ^ (p.groupRate * a + τ) * h ^ (c * a) := by gcongr
    _ = (m : ℝ) * (2 : ℝ) ^ v.blocks * h ^ (p.groupRate * a + τ + c * a) := by rw [Real.rpow_add hh' _ (c * a)]; ring
    _ ≤ (m : ℝ) * (2 : ℝ) ^ v.blocks * h ^ (b + (-a + τ)) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply Real.rpow_le_rpow_of_exponent_le hh
      push_cast at small; linarith
    _ = m * ((2 : ℝ) ^ v.blocks * h ^ b) * h ^ (-a + τ) := by rw [Real.rpow_add hh']; ring
    _ ≤ X := by unfold X; gcongr
  have ext : (v.batch * e : ℕ) ≤ X := calc
    _ = (v.batch : ℝ) * e := Nat.cast_mul _ _
    _ ≤ v.batch * ((m : ℝ) * h ^ (-(2 * a))) := by gcongr
    _ = (m : ℝ) * v.batch * h ^ (-(2 * a)) := by ring
    _ ≤ X := by unfold X; gcongr; linarith
  have work : v.work m e h a c ≤ 3 * X := by
    unfold Levels.work
    change v.finalBudget m ≤ X at hterm
    linarith only [control, hterm, ext]
  constructor
  · calc
      _ ≤ h ^ τ * (h ^ τ * X) := mul_le_mul_of_nonneg_left
        (work.trans (mul_le_mul_of_nonneg_right large hx)) (by positivity)
      _ = (m : ℝ) * v.batch * h ^ (τ + (τ + (-a + τ))) := by
        rw [Real.rpow_add hh' τ, Real.rpow_add hh' τ]; unfold X; ring
      _ ≤ _ := by gcongr; dsimp [τ]; nlinarith
  · calc
      _ ≤ h ^ τ * h ^ (b + (1 + δ / 3) * a + τ) := mul_le_mul_of_nonneg_left hwidth (by positivity)
      _ = h ^ (τ + (b + (1 + δ / 3) * a + τ)) := (Real.rpow_add hh' _ _).symm
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hh (by unfold τ; nlinarith)

/-- One stage can accept any input dictionary for which installations
are supplied. Its output uses the fixed smaller dictionary bound. -/
theorem Levels.stage_of_installations {n c T₀ S : ℕ} {a b ξ : ℝ}
    (ha : 0 < a) (hδ : 0 < δ) (small : (p.groupRate + c + 1 : ℕ) * a ≤ b)
    (hv : v.Suits n T₀ a b ξ) (hc : ∀ m, v.Costs n m a b (a * δ / 6))
    (hg : 3 ≤ (Nat.clog 2 n : ℝ) ^ (a * δ / 6))
    (h : ∀ (x y : Wire) (G : Diagram K x y) (m u : ℕ) (labels : Finset (Table K)),
      n ≤ m → (m : ℝ) ≤ (n : ℝ) ^ (11 / 10 : ℝ) → G.cost ≤ m →
      G.Admits u labels → labels.card ≤ S → (u : ℝ) ≤ (Nat.clog 2 n : ℝ) ^ b →
      ((wd x + wd y : ℕ) : ℝ) ≤ m * (Nat.clog 2 n : ℝ) ^ (-(2 * a)) → v.Installed n m c a G.eval) :
    ArityStep K n S (Shaving.dictionary n) b δ a ξ := by
  intro x y k s u m hnet hu hs hl hm he
  obtain ⟨labels, hlabels, hnet⟩ := hnet
  obtain ⟨G, rfl, had, hsc⟩ := hnet.diagram
  obtain ⟨I, hfew, hsize, hwidth⟩ := h x y G m u labels hl hm (hsc.le.trans hs) had hlabels hu he
  obtain ⟨t, ht, hnet⟩ := I.labeled hfew
  obtain ⟨hc, hw⟩ := costs v ha hδ small hv (hc m) hg he
  have hpos : 1 ≤ v.batch := by unfold Levels.batch; exact Nat.one_le_iff_ne_zero.mpr (by positivity)
  have hbatch : (v.batch : ℝ) ≤ (n : ℝ) ^ ξ := by
    rcases hv with ⟨_, _, _, _, _, _, _, _, _, _, _, _, h⟩
    exact h
  exact ⟨v.batch, t, I.u, hpos, hbatch, hnet, (Nat.cast_le.mpr ht).trans (hsize.trans hc), hwidth.trans hw⟩

/-- An encoding must supply *one* diagram after summing all branches.
The bound on short labels is shared with the next compression stage. -/
def Installable (F : Type) [Field F] : Prop :=
  ∀ δ β : ℝ, 0 < δ → δ ≤ 1 / 10 → 0 < β → β ≤ 1 / 2 →
    ∃ (p : Design δ) (A T₀ c : ℕ) (L : Type) (_ : Field L) (_ : Finite L) (_ : Algebra F L),
      ∀ a b ξ : ℝ, 0 < a → (p.groupRate + c + 1 : ℕ) * a < β → β ≤ b → b ≤ 1 / 2 → 0 < ξ →
      ∃ M : ℕ, ∀ᶠ n : ℕ in atTop, ∃ v : Levels p M, v.Suits n T₀ a b ξ ∧
        ∀ (K : Type) [Field K] [Fintype K] [Algebra L K] [Algebra F K] [IsScalarTower F L K],
          let h := Nat.clog 2 n
          A * (1 + h ^ 4) ^ A ≤ Fintype.card K → Fintype.card K ≤ h ^ (5 * A + 2) →
          ∀ (x y : Wire) (G : Diagram K x y) (m u : ℕ) (labels : Finset (Table K)),
            n ≤ m → (m : ℝ) ≤ (n : ℝ) ^ (11 / 10 : ℝ) → G.cost ≤ m →
            G.Admits u labels → labels.card ≤ Shaving.dictionary n → (u : ℝ) ≤ (h : ℝ) ^ b →
            ((wd x + wd y : ℕ) : ℝ) ≤ m * (h : ℝ) ^ (-(2 * a)) → v.Installed n m c a G.eval

theorem Installable.reduction {F : Type} [Field F] (install : Installable F) : ArityReduction F := by
  apply Shaving.UniformStage.reduction
  intro δ β hδ hδ' hβ hβ'
  obtain ⟨p, A, T₀, c, L, _, _, _, go⟩ := install δ β hδ hδ' hβ hβ'
  let q := p.groupRate + c + 1
  have hq : 1 ≤ (q : ℝ) := by unfold q; push_cast; linarith
  refine ⟨β / q, A, L, inferInstance, inferInstance, inferInstance, by positivity, ?_⟩
  intro a b ξ ha ha' hb hb' hξ
  have small : (q : ℝ) * a < β := by rwa [lt_div_iff₀ (by positivity), mul_comm] at ha'
  have ha1 : a ≤ 1 := by nlinarith
  have hτ : 0 < a * δ / 6 := by positivity
  obtain ⟨M, hm⟩ := go a b ξ ha small hb hb' hξ
  have hc := p.costs (M := M) (T₀ := T₀) (ξ := ξ) (b := b) hτ ha1 (by linarith)
  have grow := (tendsto_rpow_atTop hτ).comp Shaving.tendsto_height
  filter_upwards [hm, hc, grow.eventually_ge_atTop 3] with n hn hc hg K _ _ _ _ _
  dsimp only
  intro hlo hhi x y k s u m hnet hu hs hl hm he
  obtain ⟨v, hv, h⟩ := hn
  exact v.stage_of_installations ha hδ (small.le.trans hb) hv (hc v hv) hg (h K hlo hhi)
    x y k s u m hnet hu hs hl hm he

end Unification.OmegaNetworks.Rounds

/-!
# Real and padding bits of a directed bundle

Additional bits are fixed to zero at both ends. They form at most
one extra span for each ordered pair of stations.
-/

noncomputable section
namespace Unification.OmegaNetworks.Diagram
open Finset Sphere.Layout
open scoped Classical

variable {F : Type} {x y : Wire} (G : Diagram F x y) (R : ℕ)

abbrev padSize (p : G.V × G.V) := padWidth R (G.width p.1 p.2) - G.width p.1 p.2
abbrev PadExtra := Σ p : G.V × G.V, Fin (G.padSize R p)

private abbrev wires (p : G.V × G.V) := {e // G.source e = p.1 ∧ G.target e = p.2}

private def splitPairs : G.E ≃ Σ p : G.V × G.V, G.wires p where
  toFun e := ⟨(G.source e, G.target e), e, rfl, rfl⟩
  invFun q := q.2.val
  left_inv _ := rfl
  right_inv := by rintro ⟨⟨v, w⟩, e, hv, hw⟩; cases hv; cases hw; rfl

private def ranges (p : G.V × G.V) : G.wires p ⊕ Fin (G.padSize R p) ≃ Fin (padWidth R (G.width p.1 p.2)) :=
  ((Fintype.equivFin _).sumCongr (Equiv.refl _)).trans
    (finSumFinEquiv.trans (finCongr (Nat.add_sub_of_le (le_padWidth R _))))

variable [Field F]

def padBits : G.E ⊕ G.PadExtra R ≃ (G.pad R).E :=
  (G.splitPairs.sumCongr (Equiv.refl _)).trans
    ((Equiv.sigmaSumDistrib _ _).symm.trans (Equiv.sigmaCongrRight (G.ranges R)))

theorem padBits_old (e : G.E) : (G.padBits R (.inl e)).1 = (G.source e, G.target e) := rfl
theorem padBits_extra (i : G.PadExtra R) : (G.padBits R (.inr i)).1 = i.1 := rfl

variable (v : G.V) (t : (G.pad R).End → Bool)

def insertEnds : G.End → (G.pad R).End :=
  Sum.map (Sum.map id (fun e => G.padBits R (.inl e))) (Sum.map id (fun e => G.padBits R (.inl e)))

def legal : Prop :=
  (∀ i : G.PadExtra R, i.1.1 = v → t (.inl (.inr (G.padBits R (.inr i)))) = false) ∧
  (∀ i : G.PadExtra R, i.1.2 = v → t (.inr (.inr (G.padBits R (.inr i)))) = false)

private abbrev State := ∀ p, G.wires p → Bool

private def pack (s : G.State) (i : (G.pad R).E) :=
  if h : i.2.val < G.width i.1.1 i.1.2 then
    s i.1 ((Fintype.equivFin (G.wires i.1)).symm ⟨i.2.val, h⟩) else false

private theorem pack_old (s : G.State) (e : G.E) :
    G.pack R s (G.padBits R (.inl e)) = s (G.source e, G.target e) ⟨e, rfl, rfl⟩ := by
  let p := (G.source e, G.target e)
  let q : G.wires p := ⟨e, rfl, rfl⟩
  let i := Fintype.equivFin (G.wires p) q
  change (if h : i.val < G.width p.1 p.2 then
    s p ((Fintype.equivFin _).symm ⟨i.val, h⟩) else false) = s p q
  rw [dite_eq_left (show i.val < G.width p.1 p.2 from i.isLt)]
  exact congrArg _ ((Fintype.equivFin (G.wires p)).symm_apply_apply q)

private theorem pack_new (s : G.State) (i : G.PadExtra R) :
    G.pack R s (G.padBits R (.inr i)) = false := by
  unfold pack
  apply dite_eq_right
  exact Nat.not_lt_of_ge (Nat.le_add_right _ _)

private def valid (s : G.State) :=
  (∀ i : (G.pad R).E, i.1.1 = v → G.pack R s i = t (.inl (.inr i))) ∧
  (∀ i : (G.pad R).E, i.1.2 = v → G.pack R s i = t (.inr (.inr i)))

private theorem admissible (hn : ∀ e, G.source e ≠ G.target e) :
    (∃ s, G.valid R v t s) ↔ G.legal R v t := by
  constructor
  · rintro ⟨s, h₁, h₂⟩
    exact ⟨fun i h => (h₁ _ h).symm.trans (G.pack_new R s i),
      fun i h => (h₂ _ h).symm.trans (G.pack_new R s i)⟩
  intro h
  let s : G.State := fun p e => if p.1 = v then t (.inl (.inr (G.padBits R (.inl e.val))))
    else t (.inr (.inr (G.padBits R (.inl e.val))))
  refine ⟨s, ?_, ?_⟩
  · intro i hi
    obtain ⟨e|j, rfl⟩ := (G.padBits R).surjective i
    · rw [pack_old]
      exact ite_eq_left hi
    · exact (G.pack_new R s j).trans (h.1 j hi).symm
  · intro i hi
    obtain ⟨e|j, rfl⟩ := (G.padBits R).surjective i
    · rw [pack_old]
      exact ite_eq_right (fun h => hn e (h.trans hi.symm))
    · exact (G.pack_new R s j).trans (h.2 j hi).symm

private theorem weight_bundled (B : Bundled F x y) (v : B.V) (x y) :
    B.diagram.weight v x y = B.weight v x y :=
  weight_ofLocal _ _ _ B.local_weight _ _ _

private theorem pad_value :
    (G.pad R).weight v (t ∘ .inl) (t ∘ .inr) =
      if h : ∃ s, G.valid R v t s then
        G.vertex ((bits x).symm (t ∘ .inl ∘ .inl)) ((bits y).symm (t ∘ .inr ∘ .inl))
          (fun e => h.choose (G.source e, G.target e) ⟨e, rfl, rfl⟩) v
      else 0 := by
  unfold pad
  rw [weight_bundled]
  unfold Bundled.weight
  split
  · rename_i hs
    have h : ∃ s, G.valid R v t s := hs
    rw [dite_eq_left h]
    rfl
  · rename_i hs
    have h : ¬∃ s, G.valid R v t s := hs
    rw [dite_eq_right h]

theorem pad_weight (hn : ∀ e, G.source e ≠ G.target e) :
    (G.pad R).weight v (t ∘ .inl) (t ∘ .inr) =
      if G.legal R v t then G.weight v (t ∘ G.insertEnds R ∘ .inl) (t ∘ G.insertEnds R ∘ .inr) else 0 := by
  rw [pad_value]
  by_cases h : G.legal R v t
  · have hs := (G.admissible R v t hn).mpr h
    rw [dite_eq_left hs, ite_eq_left h]
    apply G.local_weight
    · rintro (i|e) he
      · simp only [Sum.elim_inl, Equiv.apply_symm_apply]; rfl
      · exact (G.pack_old R hs.choose e).symm.trans (hs.choose_spec.1 _ he)
    · rintro (i|e) he
      · simp only [Sum.elim_inl, Equiv.apply_symm_apply]; rfl
      · exact (G.pack_old R hs.choose e).symm.trans (hs.choose_spec.2 _ he)
  · rw [dite_eq_right ((G.admissible R v t hn).not.mpr h), ite_eq_right h]

end Unification.OmegaNetworks.Diagram
end

/-!
# Recognizing a parallel bundle at either endpoint

Both local patterns see the same set of ordered pairs of span
indices, counted once per wire. They can agree on one pair to carry
an extra padding span without inspecting any long host names.
-/

noncomputable section
namespace Unification.OmegaNetworks.Assembly
open Finset Coloring
open scoped Classical

variable {F : Type} {d k e : ℕ}

namespace Pattern
variable (A : Pattern F d k e) (j : B k) (s : B e)

def target := (A.peer j s).map fun u => (u.1, u.2.1)
def opposite := ((A.peer j s).map fun u => u.2.2).getD 0
def mark := if A.direction j s then (A.opposite j s, s) else (s, A.opposite j s)

abbrev Slice := {t : A.Pin j // A.target j t.1 = A.target j s ∧ A.direction j t.1 = A.direction j s}
def marks := univ.image (fun t : A.Slice j s => A.mark j t.val.1)

def pick (q : Finset (B e × B e)) := if h : q.Nonempty then h.choose else (0, 0)

def extra (R : ℕ) : ℕ :=
  if 0 < A.width j s ∧ (A.target j s).isSome ∧ A.mark j s = pick (A.marks j s)
  then let n := Fintype.card (A.Slice j s); Diagram.padWidth R n - n else 0

end Pattern

namespace Scheme
variable {S : Scheme F} {r : S.format.obj}
abbrev arc (S : Scheme F) (r : S.format.obj) (a : S.Span) := (S.pattern r a.1).target a.1.2.2 a.2
abbrev mark (S : Scheme F) (r : S.format.obj) (a : S.Span) := (S.pattern r a.1).mark a.1.2.2 a.2
abbrev extra (S : Scheme F) (r : S.format.obj) (R : ℕ) (a : S.Span) :=
  (S.pattern r a.1).extra a.1.2.2 a.2 R

def Resolved (S : Scheme F) (r : S.format.obj) : Prop :=
  ∀ u s t, 0 < S.width r (u, s) → 0 < S.width r (u, t) →
    (S.peer r (u, s)).map Prod.fst = (S.peer r (u, t)).map Prod.fst → S.arc r (u, s) = S.arc r (u, t)

theorem destination (a : S.Span) : (S.peer r a).map Prod.fst =
    (S.arc r a).map (fun v => ((r a.1.1).1 v.1, a.1.2.1, v.2)) := by
  unfold peer arc Pattern.target
  cases (S.pattern r a.1).peer a.1.2.2 a.2 <;> rfl

theorem mark_eq {a b : S.Span} (h : S.peer r a = some b) :
    S.mark r a = if S.direction r a then (b.2, a.2) else (a.2, b.2) := by
  have ht : (S.pattern r a.1).opposite a.1.2.2 a.2 = b.2 := by
    unfold peer at h
    unfold Pattern.opposite
    cases he : (S.pattern r a.1).peer a.1.2.2 a.2 <;> simp [he] at h ⊢
    exact congrArg Prod.snd h
  simp only [mark, Pattern.mark, ht, direction]
  congr! 2

namespace Presentation
variable [Field F] {x y : Wire} {G : Diagram F x y} (p : S.Presentation r G)
    (hd : p.Directed) (hr : S.Resolved r)

theorem end_station (i : G.End) : (p.toSeating.ends i).1.1 = p.vertex (G.station i) := by
  obtain ⟨⟨v, j⟩, rfl⟩ := G.portEquiv.surjective i
  rw [G.station_port, p.toSeating.ends_at]
  rfl

def endOf (G : Diagram F x y) (z : G.E) : Bool → G.End
  | false => .inl (.inr z)
  | true => .inr (.inr z)

def node (a : G.V × G.V) (t : Bool) := cond t a.2 a.1
abbrev pair (G : Diagram F x y) (z : G.E) := (G.source z, G.target z)
def tip (z : G.E) (t : Bool) := p.toSeating.ends (endOf G z t)

theorem at_tip (z : G.E) (t : Bool) : (p.tip z t).1.1 = p.vertex (node (pair G z) t) := by
  unfold tip
  rw [p.end_station]
  cases t <;> rfl

theorem link_tip (z : G.E) (t : Bool) : S.Joins r (p.tip z t) (p.tip z (!t)) := by
  cases t
  · exact p.internal z
  · exact (p.internal z).symm p.proper

include hd in
theorem dir_tip (z : G.E) (t : Bool) : S.direction r (p.tip z t).1 = t := by
  unfold tip
  rw [hd]
  cases t <;> rfl

abbrev stamp (z : G.E) := ((p.tip z false).1.2, (p.tip z true).1.2)
abbrev PairEdges (G : Diagram F x y) (a : G.V × G.V) := {z // G.source z = a.1 ∧ G.target z = a.2}
def marks (a : G.V × G.V) := univ.image (fun z : PairEdges G a => p.stamp z.val)

include hd in
theorem stamp_tip (z : G.E) (t : Bool) : S.mark r (p.tip z t).1 = p.stamp z := by
  rw [mark_eq (p.link_tip z t).1, p.dir_tip hd]
  cases t <;> rfl

theorem linked {q : S.Pin r} (h : (S.peer r q.1).isSome) : ∃ z t, p.tip z t = q := by
  obtain ⟨(i|z)|(i|z), rfl⟩ := p.toSeating.ends.surjective q
  · simp [p.input] at h
  · exact ⟨z, false, rfl⟩
  · simp [p.output] at h
  · exact ⟨z, true, rfl⟩

include hd hr in
theorem same_pair (z : G.E) (t : Bool) (q : S.Pin r) :
    (q.1.1 = (p.tip z t).1.1 ∧ S.arc r q.1 = S.arc r (p.tip z t).1 ∧ S.direction r q.1 = t) ↔
    ∃ w, pair G w = pair G z ∧ p.tip w t = q := by
  constructor
  · rintro ⟨hv, ha, hd'⟩
    have he : (S.peer r q.1).map Prod.fst = some (p.tip z (!t)).1.1 := by
      rw [destination, ha, hv, ← destination, (p.link_tip z t).1]
      rfl
    have hq : (S.peer r q.1).isSome := by
      cases h : S.peer r q.1 <;> simp [h] at he ⊢
    obtain ⟨w, s, rfl⟩ := p.linked hq
    rw [p.dir_tip hd] at hd'
    subst s
    rw [(p.link_tip w t).1, Option.map_some, Option.some.injEq, p.at_tip, p.at_tip] at he
    rw [p.at_tip, p.at_tip] at hv
    have h₁ := p.vertex.injective hv
    have h₂ := p.vertex.injective he
    refine ⟨w, ?_, rfl⟩
    cases t
    · exact Prod.ext h₁ h₂
    · exact Prod.ext h₂ h₁
  · rintro ⟨w, hw, rfl⟩
    have he (s : Bool) : (p.tip w s).1.1 = (p.tip z s).1.1 := by rw [p.at_tip, p.at_tip, hw]
    refine ⟨he t, ?_, p.dir_tip hd w t⟩
    have hh : (S.peer r (p.tip w t).1).map Prod.fst = (S.peer r (p.tip z t).1).map Prod.fst := by
      rw [(p.link_tip w t).1, (p.link_tip z t).1, Option.map_some, Option.map_some, he]
    generalize hx : p.tip w t = i at *
    generalize hy : p.tip z t = j at *
    obtain ⟨⟨v, x⟩, l⟩ := i
    obtain ⟨⟨u, y⟩, k⟩ := j
    have hv : v = u := by simpa [hx, hy] using he t
    subst v
    exact hr _ _ _ l.pos k.pos hh

private abbrev Slice (s : S.Span) := (S.pattern r s.1).Slice s.1.2.2 s.2

omit [Field F] in
private theorem local_bit (q : S.Pin r) (v : S.Vtx) (h : q.1.1 = v) :
    ∃ i, S.port r v i = q := by
  rcases q with ⟨⟨u, s⟩, i⟩
  subst v
  exact ⟨⟨s, i⟩, rfl⟩

include hd hr in
private theorem slice (z : G.E) (t : Bool) :
    let s := (p.tip z t).1
    ∃ e : Slice (r := r) s ≃ PairEdges G (pair G z), ∀ i,
      p.tip (e i).val t = S.port r s.1 i.val := by
  intro s
  have exists' (i : Slice (r := r) s) :
      ∃ w : PairEdges G (pair G z), p.tip w.val t = S.port r s.1 i.val := by
    obtain ⟨w, hw, he⟩ := (p.same_pair hd hr z t (S.port r s.1 i.val)).mp
      ⟨rfl, i.property.1, i.property.2.trans (p.dir_tip hd z t)⟩
    exact ⟨⟨w, Prod.mk.inj hw⟩, he⟩
  choose f hf using exists'
  have inj : Function.Injective f := by
    intro i j he
    apply Subtype.ext
    have h := (hf i).symm.trans (he ▸ hf j)
    have h₁ : i.val.1 = j.val.1 := congrArg (fun t : S.Pin r => t.1.2) h
    exact Sigma.ext h₁ ((Fin.heq_ext_iff (congrArg (fun z => S.width r (s.1, z)) h₁)).mpr
      (congrArg (fun t : S.Pin r => t.2.val) h))
  have surj : Function.Surjective f := by
    intro w
    obtain ⟨h₁, h₂, h₃⟩ := (p.same_pair hd hr z t _).mpr ⟨w.val, Prod.ext w.2.1 w.2.2, rfl⟩
    obtain ⟨i, hi⟩ := local_bit (p.tip w.val t) s.1 h₁
    rw [← hi] at h₂ h₃
    let k : Slice (r := r) s := ⟨i, h₂, h₃.trans (p.dir_tip hd z t).symm⟩
    have he := p.toSeating.ends.injective ((hf k).trans hi)
    refine ⟨k, Subtype.ext ?_⟩
    cases t
    · exact Sum.inr.inj (Sum.inl.inj he)
    · exact Sum.inr.inj (Sum.inr.inj he)
  exact ⟨Equiv.ofBijective f ⟨inj, surj⟩, hf⟩

include hd hr in
theorem extra_tip (R : ℕ) (z : G.E) (t : Bool) :
    S.extra r R (p.tip z t).1 =
      if p.stamp z = Pattern.pick (p.marks (pair G z)) then G.padSize R (pair G z) else 0 := by
  let s := (p.tip z t).1
  let A := S.pattern r s.1
  let j := s.1.2.2
  obtain ⟨e, he⟩ := p.slice hd hr z t
  have hc : Fintype.card (A.Slice j s.2) = G.width (G.source z) (G.target z) :=
    Fintype.card_congr e
  have hv (i : A.Slice j s.2) : A.mark j i.val.1 = p.stamp (e i).val :=
    (congrArg (fun b : S.Pin r => S.mark r b.1) (he i).symm).trans (p.stamp_tip hd _ t)
  have hm : A.marks j s.2 = p.marks (pair G z) := by
    ext q
    simp only [Pattern.marks, marks, mem_image, mem_univ, true_and]
    constructor
    · rintro ⟨i, rfl⟩
      exact ⟨e i, (hv i).symm⟩
    · rintro ⟨w, rfl⟩
      obtain ⟨i, rfl⟩ := e.surjective w
      exact ⟨i, hv i⟩
  have ha : (A.target j s.2).isSome := by
    have he := destination (r := r) s
    rw [(p.link_tip z t).1] at he
    cases hh : A.target j s.2
    · change S.arc r s = none at hh
      simp [hh] at he
    · rfl
  have hp : 0 < A.width j s.2 := (p.tip z t).2.pos
  have hs : A.mark j s.2 = p.stamp z := p.stamp_tip hd z t
  change A.extra j s.2 R = _
  simp only [Pattern.extra, hp, ha, hs, hm, hc, true_and]

end Presentation
end Scheme
end Unification.OmegaNetworks.Assembly
end

/-! # A bijection between padding ends and their local span addresses -/

noncomputable section
namespace Unification.OmegaNetworks.Assembly.Scheme
open Coloring Finset
open scoped Classical

variable {F : Type} {S : Scheme F} {r : S.format.obj} {R : ℕ}

abbrev Extra (S : Scheme F) (r : S.format.obj) (R : ℕ) := Σ a : S.Span, Fin (S.extra r R a)

theorem extra_pos {a : S.Span} (h : 0 < S.extra r R a) :
    0 < S.width r a ∧ (S.peer r a).isSome := by
  unfold extra Pattern.extra at h
  split at h
  · rename_i hh
    refine ⟨hh.1, ?_⟩
    have he := congrArg Option.isSome (destination (r := r) a)
    simpa only [Option.isSome_map] using he.trans (by simpa only [Option.isSome_map] using hh.2.1)
  · exact (lt_irrefl _ h).elim

namespace Presentation
variable [Field F] {x y : Wire} {G : Diagram F x y} (p : S.Presentation r G)
    (hd : p.Directed) (hr : S.Resolved r)

private theorem pick_exists (a : G.V × G.V) (ha : 0 < G.padSize R a) :
    ∃ z, pair G z = a ∧ p.stamp z = Pattern.pick (p.marks a) := by
  have h : 0 < G.width a.1 a.2 := by
    by_contra! hn
    simp [Diagram.padSize, Nat.eq_zero_of_le_zero hn] at ha
  have : Nonempty (PairEdges G a) := Fintype.card_pos_iff.mp h
  have hn : (p.marks a).Nonempty := univ_nonempty.image _
  have hp : Pattern.pick (p.marks a) ∈ p.marks a := by
    rw [Pattern.pick, dite_eq_left hn]; exact hn.choose_spec
  obtain ⟨z, _, hz⟩ := mem_image.mp hp
  exact ⟨z.val, Prod.ext z.property.1 z.property.2, hz⟩

def chosen (i : G.PadExtra R) := (p.pick_exists i.1 i.2.pos).choose

theorem chosen_spec (i : G.PadExtra R) : pair G (p.chosen i) = i.1 ∧
    p.stamp (p.chosen i) = Pattern.pick (p.marks i.1) := (p.pick_exists i.1 i.2.pos).choose_spec

abbrev dock (i : G.PadExtra R) (t : Bool) := (p.tip (p.chosen i) t).1

include hd hr in
theorem dock_size (i : G.PadExtra R) (t : Bool) : S.extra r R (p.dock i t) = G.padSize R i.1 := by
  rw [dock, p.extra_tip hd hr, (p.chosen_spec i).1, ite_eq_left (p.chosen_spec i).2]

theorem dock_at (i : G.PadExtra R) (t : Bool) : (p.dock i t).1 = p.vertex (node i.1 t) := by
  rw [dock, p.at_tip, (p.chosen_spec i).1]

def inserted (q : G.PadExtra R × Bool) : S.Extra r R :=
  ⟨p.dock q.1 q.2, q.1.2.cast (p.dock_size hd hr _ _).symm⟩

theorem inserted_inj : Function.Injective (p.inserted (R := R) hd hr) := by
  rintro ⟨i, t⟩ ⟨j, u⟩ h
  have e : p.dock i t = p.dock j u := congrArg (fun q : S.Extra r R => q.1) h
  have et : t = u := (p.dir_tip hd _ _).symm.trans ((congrArg (S.direction r) e).trans (p.dir_tip hd _ _))
  subst u
  have ho : p.dock i (!t) = p.dock j (!t) := Option.some.inj
    ((p.link_tip _ t).1.symm.trans ((congrArg (S.peer r) e).trans (p.link_tip _ t).1))
  have eq s (he : p.dock i s = p.dock j s) : node i.1 s = node j.1 s :=
    p.vertex.injective ((p.dock_at _ s).symm.trans ((congrArg Prod.fst he).trans (p.dock_at _ s)))
  have ha : i.1 = j.1 := by
    cases t
    · exact Prod.ext (eq _ e) (eq _ ho)
    · exact Prod.ext (eq _ ho) (eq _ e)
  have hb : i.2.val = j.2.val := congrArg (fun k => k.2.val) h
  exact Prod.ext (Sigma.ext ha ((Fin.heq_ext_iff (congrArg (G.padSize R) ha)).mpr hb)) rfl

theorem inserted_surj : Function.Surjective (p.inserted (R := R) hd hr) := by
  rintro ⟨a, j⟩
  obtain ⟨hw, hp⟩ := extra_pos j.pos
  obtain ⟨z, t, ht⟩ := p.linked (q := ⟨a, ⟨0, hw⟩⟩) hp
  have ha : (p.tip z t).1 = a := congrArg Sigma.fst ht
  have h := p.extra_tip hd hr R z t
  rw [ha] at h
  have hs : p.stamp z = Pattern.pick (p.marks (pair G z)) := by
    by_contra hn
    rw [ite_eq_right hn] at h
    exact Nat.ne_of_gt j.pos h
  rw [ite_eq_left hs] at h
  let i : G.PadExtra R := ⟨pair G z, j.cast h⟩
  have he : p.stamp (p.chosen i) = p.stamp z := (p.chosen_spec i).2.trans hs.symm
  have hc : p.dock i t = a := by
    refine (Prod.ext ((p.dock_at i t).trans (p.at_tip z t).symm) ?_).trans ha
    cases t
    · exact congrArg Prod.fst he
    · exact (Prod.mk.inj he).2
  refine ⟨(i, t), Sigma.ext hc ?_⟩
  exact (Fin.heq_ext_iff (congrArg (S.extra r R) hc)).mpr rfl

def adds (R : ℕ) : G.PadExtra R × Bool ≃ S.Extra r R :=
  Equiv.ofBijective (p.inserted hd hr) ⟨p.inserted_inj hd hr, p.inserted_surj hd hr⟩

include hd hr in
theorem extra_peer {a b : S.Span} (h : S.peer r a = some b) : S.extra r R a = S.extra r R b := by
  by_cases ha : 0 < S.width r a
  · obtain ⟨z, t, ht⟩ := p.linked (q := ⟨a, ⟨0, ha⟩⟩) (by simp [h])
    have he : (p.tip z t).1 = a := congrArg Sigma.fst ht
    have hb : (p.tip z (!t)).1 = b := Option.some.inj ((p.link_tip z t).1.symm.trans (he ▸ h))
    rw [← he, ← hb, p.extra_tip hd hr, p.extra_tip hd hr]
  have hb : ¬0 < S.width r b := by rwa [← (p.proper _ _ h).2.1]
  exact (Nat.eq_zero_of_not_pos (fun e => ha (extra_pos e).1)).trans
    (Nat.eq_zero_of_not_pos (fun e => hb (extra_pos e).1)).symm

end Presentation
end Unification.OmegaNetworks.Assembly.Scheme
end

/-!
# Padding a local pattern

A second copy of the span indices holds the extra bits. The label
and navigation records do not change, only the decoder.
-/

noncomputable section
namespace Unification.OmegaNetworks.Assembly
open Coloring
open scoped Classical

variable {F : Type} {d k e : ℕ}

namespace Pattern
def tag (e : ℕ) : Bool × B e ≃ B (e + 1) := Fintype.equivOfCardEq (by simp [pow_succ'])

variable (A : Pattern F d k e) (R : ℕ)

def length (j : B k) (s : B (e + 1)) :=
  let u := (tag e).symm s
  cond u.1 (A.extra j u.2 R) (A.width j u.2)

theorem length_at (j : B k) (b : Bool) (s : B e) :
    A.length R j (tag e (b, s)) = cond b (A.extra j s R) (A.width j s) := by
  simp only [length, Equiv.symm_apply_apply]

def padded [Zero F] : Pattern F d k (e + 1) where
  width := A.length R
  direction j t := A.direction j ((tag e).symm t).2
  peer j t := (A.peer j ((tag e).symm t).2).map (fun u => (u.1, u.2.1, tag e (((tag e).symm t).1, u.2.2)))
  value j f :=
    if ∀ s (i : Fin (A.extra j s R)), f (tag e (true, s)) (i.cast (A.length_at R j true s).symm) = false
    then A.value j (fun s i => f (tag e (false, s)) (i.cast (A.length_at R j false s).symm))
    else 0

end Pattern
namespace Scheme
variable [Field F] (S : Scheme F) (r : S.format.obj) (R : ℕ)

abbrev padded : Scheme F := { S with e := S.e + 1, decode := fun i => (S.decode i).padded R }

def seatPad (b : Bool) (a : S.Span) : (S.padded R).Span := (a.1, Pattern.tag _ (b, a.2))

theorem width_pad (b : Bool) (a : S.Span) :
    (S.padded R).width r (S.seatPad R b a) = cond b (S.extra r R a) (S.width r a) :=
  (S.pattern r a.1).length_at R _ _ _

theorem direction_pad (b : Bool) (a : S.Span) :
    (S.padded R).direction r (S.seatPad R b a) = S.direction r a := by
  simp only [direction, pattern, padded, Pattern.padded, seatPad, Equiv.symm_apply_apply]

theorem peer_pad (b : Bool) (a : S.Span) :
    (S.padded R).peer r (S.seatPad R b a) = (S.peer r a).map (S.seatPad R b) := by
  simp only [peer, pattern, padded, Pattern.padded, seatPad, Equiv.symm_apply_apply, Option.map_map]
  rfl

theorem seatPad_surj (s : (S.padded R).Span) : ∃ b a, S.seatPad R b a = s := by
  obtain ⟨v, t⟩ := s
  obtain ⟨⟨b, u⟩, rfl⟩ := (Pattern.tag S.e).surjective t
  exact ⟨b, (v, u), rfl⟩

theorem seatPad_inj {b c : Bool} {a t : S.Span} (h : S.seatPad R b a = S.seatPad R c t) :
    b = c ∧ a = t := by
  obtain ⟨h₁, h₂⟩ := Prod.mk.inj h
  obtain ⟨he, hs⟩ := Prod.mk.inj ((Pattern.tag S.e).injective h₂)
  exact ⟨he, Prod.ext h₁ hs⟩

theorem proper_pad {x y : Wire} {G : Diagram F x y} (p : S.Presentation r G)
    (hd : p.Directed) (hr : S.Resolved r) : (S.padded R).Proper r := by
  intro s t h
  obtain ⟨b, a, rfl⟩ := S.seatPad_surj R s
  rw [peer_pad] at h
  obtain ⟨u, hu, rfl⟩ := Option.map_eq_some_iff.mp h
  obtain ⟨h₁, h₂, h₃⟩ := p.proper _ _ hu
  rw [peer_pad, h₁, Option.map_some, width_pad, width_pad, h₂, p.extra_peer hd hr hu, direction_pad, direction_pad]
  exact ⟨rfl, rfl, h₃⟩

abbrev padPin (b : Bool) := Σ a : S.Span, Fin (cond b (S.extra r R a) (S.width r a))

def liftPad (b : Bool) (i : S.padPin r R b) : (S.padded R).Pin r :=
  ⟨S.seatPad R b i.1, i.2.cast (S.width_pad r R b i.1).symm⟩

private theorem liftPad_inj (b : Bool) : Function.Injective (S.liftPad r R b) := by
  rintro ⟨a, i⟩ ⟨t, j⟩ h
  have ht : a = t := (S.seatPad_inj R (congrArg Sigma.fst h)).2
  subst t
  have he : i = j := Fin.ext (congrArg (fun t => t.2.val) h)
  rw [he]

def padPins : S.Pin r ⊕ S.Extra r R ≃ (S.padded R).Pin r :=
  Equiv.ofBijective (Sum.elim (S.liftPad r R false) (S.liftPad r R true)) (by
    constructor
    · rintro (i|i) (j|j) h
      · exact congrArg Sum.inl (S.liftPad_inj r R false h)
      · exact Bool.false_ne_true (S.seatPad_inj R (congrArg Sigma.fst h)).1 |>.elim
      · exact Bool.false_ne_true (S.seatPad_inj R (congrArg Sigma.fst h.symm)).1 |>.elim
      · exact congrArg Sum.inr (S.liftPad_inj r R true h)
    · rintro ⟨s, i⟩
      obtain ⟨b, a, rfl⟩ := S.seatPad_surj R s
      let q : S.padPin r R b := ⟨a, i.cast (S.width_pad r R b a)⟩
      cases b
      · exact ⟨.inl q, rfl⟩
      · exact ⟨.inr q, rfl⟩)

def clear (v : S.Vtx) (t : (S.padded R).Pin r → Bool) :=
  ∀ j : S.Extra r R, j.1.1 = v → t (S.liftPad r R true j) = false

theorem table_pad (v : S.Vtx) (t : (S.padded R).Pin r → Bool) :
    (S.padded R).table r v (t ∘ (S.padded R).port r v) =
      if S.clear r R v t then S.table r v (t ∘ S.liftPad r R false ∘ S.port r v) else 0 := by
  have h : S.clear r R v t ↔ ∀ s (i : Fin (S.extra r R (v, s))),
      t (S.liftPad r R true ⟨(v, s), i⟩) = false := by
    refine ⟨fun h s i => h ⟨(v, s), i⟩ rfl, ?_⟩
    rintro h ⟨⟨w, s⟩, i⟩ rfl
    exact h s i
  simp only [h]
  rfl

end Scheme
end Unification.OmegaNetworks.Assembly
end

/-! # Presenting the padded diagram on the original navigation network -/

noncomputable section
namespace Unification.OmegaNetworks.Assembly.Scheme.Presentation
open Coloring
open scoped Classical

variable {F : Type} [Field F] {x y : Wire} {S : Scheme F} {r : S.format.obj} {G : Diagram F x y}
  (p : S.Presentation r G) (hd : p.Directed) (hr : S.Resolved r) (R : ℕ)

theorem weight_at (t : S.Pin r → Bool) (v : G.V) :
    S.table r (p.vertex v) (t ∘ S.port r (p.vertex v)) =
      G.weight v (t ∘ p.toSeating.ends ∘ .inl) (t ∘ p.toSeating.ends ∘ .inr) := by
  rw [p.sample]
  change Transcript.sample _ _ = Transcript.sample _ (fun j => t (p.toSeating.ends (G.portEquiv ⟨v, j⟩)))
  apply congrArg (Transcript.sample _)
  funext i
  exact congrArg t (p.toSeating.ends_at v i).symm

private def reorder (X Y E U : Type) :
    ((X ⊕ E) ⊕ (Y ⊕ E)) ⊕ (U × Bool) ≃ (X ⊕ E ⊕ U) ⊕ (Y ⊕ E ⊕ U) where
  toFun
    | .inl (.inl i) => .inl (i.map id .inl)
    | .inl (.inr i) => .inr (i.map id .inl)
    | .inr (i, false) => .inl (.inr (.inr i))
    | .inr (i, true) => .inr (.inr (.inr i))
  invFun
    | .inl (.inl i) => .inl (.inl (.inl i))
    | .inl (.inr (.inl i)) => .inl (.inl (.inr i))
    | .inl (.inr (.inr i)) => .inr (i, false)
    | .inr (.inl i) => .inl (.inr (.inl i))
    | .inr (.inr (.inl i)) => .inl (.inr (.inr i))
    | .inr (.inr (.inr i)) => .inr (i, true)
  left_inv := by rintro (((_|_)|(_|_))|⟨_, _|_⟩) <;> rfl
  right_inv := by rintro ((_|_|_)|(_|_|_)) <;> rfl

private def combine : G.End ⊕ (G.PadExtra R × Bool) ≃ (G.pad R).End :=
  (reorder _ _ _ _).trans (((Equiv.refl _).sumCongr (G.padBits R)).sumCongr
    ((Equiv.refl _).sumCongr (G.padBits R)))

def padEnds : (G.pad R).End ≃ (S.padded R).Pin r :=
  (combine R).symm.trans ((p.toSeating.ends.sumCongr (p.adds hd hr R)).trans (S.padPins r R))

theorem pad_old (i : G.End) :
    p.padEnds hd hr R (G.insertEnds R i) = S.liftPad r R false (p.toSeating.ends i) := by
  have h : G.insertEnds R i = combine R (.inl i) := by rcases i with (_|_)|(_|_) <;> rfl
  simp only [padEnds, h, Equiv.trans_apply, Equiv.symm_apply_apply]
  rfl

theorem pad_extra (i : G.PadExtra R) (t : Bool) :
    p.padEnds hd hr R (endOf (G.pad R) (G.padBits R (.inr i)) t) =
      S.liftPad r R true (p.adds hd hr R (i, t)) := by
  have h : endOf (G.pad R) (G.padBits R (.inr i)) t = combine R (.inr (i, t)) := by cases t <;> rfl
  simp only [padEnds, h, Equiv.trans_apply, Equiv.symm_apply_apply]
  rfl

private theorem pad_cases (q : (G.pad R).End) :
    (∃ i, G.insertEnds R i = q) ∨ (∃ i t, endOf (G.pad R) (G.padBits R (.inr i)) t = q) := by
  obtain ⟨i|⟨i, t⟩, rfl⟩ := (combine R).surjective q
  · exact .inl ⟨i, by rcases i with (_|_)|(_|_) <;> rfl⟩
  · exact .inr ⟨i, t, by cases t <;> rfl⟩

theorem pad_station (i : (G.pad R).End) : (p.padEnds hd hr R i).1.1 = p.vertex ((G.pad R).station i) := by
  rcases pad_cases R i with ⟨q, rfl⟩|⟨q, t, rfl⟩
  · rw [pad_old]
    have he : (G.pad R).station (G.insertEnds R q) = G.station q := by
      rcases q with (_|_)|(_|_) <;> rfl
    rw [he]; exact p.end_station q
  · rw [pad_extra]
    have he : (G.pad R).station (endOf (G.pad R) (G.padBits R (.inr q)) t) = node q.1 t := by
      cases t <;> rfl
    rw [he]; exact p.dock_at q t

theorem pad_direction (i : (G.pad R).End) : (S.padded R).direction r (p.padEnds hd hr R i).1 = i.isRight := by
  rcases pad_cases R i with ⟨q, rfl⟩|⟨q, t, rfl⟩
  · rw [pad_old, liftPad, direction_pad, hd]
    cases q <;> rfl
  · rw [pad_extra, liftPad, direction_pad]
    change S.direction r (p.dock q t) = _
    rw [dock, p.dir_tip hd]
    cases t <;> rfl

private theorem clear_iff (v : G.V) (t : (S.padded R).Pin r → Bool) :
    S.clear r R (p.vertex v) t ↔ G.legal R v (t ∘ p.padEnds hd hr R) := by
  have eq (i : G.PadExtra R) (b : Bool) :
      (t ∘ p.padEnds hd hr R) (endOf (G.pad R) (G.padBits R (.inr i)) b) =
        t (S.liftPad r R true (p.adds hd hr R (i, b))) := congrArg t (p.pad_extra hd hr R i b)
  constructor
  · intro h
    have hu (i : G.PadExtra R) (b : Bool) (hi : node i.1 b = v) :=
      (eq i b).trans (h _ ((p.dock_at i b).trans (congrArg p.vertex hi)))
    exact ⟨fun i => hu i false, fun i => hu i true⟩
  · intro h j hj
    obtain ⟨⟨i, b⟩, rfl⟩ := (p.adds hd hr R).surjective j
    have he := p.vertex.injective ((p.dock_at i b).symm.trans hj)
    rw [← eq]
    cases b
    · exact h.1 i he
    · exact h.2 i he

variable (hn : ∀ i, G.source i ≠ G.target i)

def padSeat : Sphere.Print.Seating (S.padded R) r (G.pad R) where
  vertex := p.vertex
  ends := p.padEnds hd hr R
  station := p.pad_station hd hr R
  value t v := by
    rw [S.table_pad]
    change _ = (G.pad R).weight v ((t ∘ p.padEnds hd hr R) ∘ .inl) ((t ∘ p.padEnds hd hr R) ∘ .inr)
    rw [G.pad_weight R v _ hn, ← p.clear_iff hd hr R]
    split
    · have he : p.padEnds hd hr R ∘ G.insertEnds R = S.liftPad r R false ∘ p.toSeating.ends :=
        funext (p.pad_old hd hr R)
      simpa only [Function.comp_assoc, ← Function.comp_assoc (p.padEnds hd hr R), he] using
        p.weight_at (t ∘ S.liftPad r R false) v
    · rfl
  empty v hv t := by
    have hz (s : B S.e) : ¬0 < S.width r (v, s) := fun h => hv (p.cover ⟨(v, s), ⟨0, h⟩⟩)
    unfold table pattern padded Pattern.padded
    dsimp only
    split
    · exact p.vacant v hv (fun i => t ⟨Pattern.tag S.e (false, i.1), i.2.cast (S.width_pad r R false (v, i.1)).symm⟩)
    · rename_i h
      exact (h (fun s i => (hz s (extra_pos (S := S) (r := r) (R := R) (a := (v, s)) i.pos).1).elim)).elim

private theorem padded_outside (q : slots x ⊕ slots y) :
    (S.padded R).peer r (p.padEnds hd hr R (boundaryEnd (G.pad R) q)).1 = none := by
  have he : boundaryEnd (G.pad R) q = G.insertEnds R (boundaryEnd G q) := by cases q <;> rfl
  rw [he, pad_old, liftPad, peer_pad, (p.no_peer _).mpr ⟨q, rfl⟩]
  rfl

def pad : (S.padded R).Presentation r (G.pad R) where
  toSeating := (p.padSeat hd hr R hn).seat
  proper := S.proper_pad r R p hd hr
  input i := by rw [Sphere.Print.Seating.ends_eq]; exact p.padded_outside hd hr R (.inl i)
  output i := by rw [Sphere.Print.Seating.ends_eq]; exact p.padded_outside hd hr R (.inr i)
  internal i := by
    rw [Sphere.Print.Seating.ends_eq]
    obtain ⟨z|j, rfl⟩ := (G.padBits R).surjective i
    · change (S.padded R).Joins r (p.padEnds hd hr R (G.insertEnds R (.inl (.inr z))))
        (p.padEnds hd hr R (G.insertEnds R (.inr (.inr z))))
      rw [pad_old, pad_old]
      refine ⟨?_, (p.internal z).2⟩
      rw [liftPad, peer_pad, (p.internal z).1]
      rfl
    · change (S.padded R).Joins r (p.padEnds hd hr R (endOf _ (G.padBits R (.inr j)) false))
        (p.padEnds hd hr R (endOf _ (G.padBits R (.inr j)) true))
      rw [pad_extra, pad_extra]
      refine ⟨?_, rfl⟩
      change (S.padded R).peer r (S.seatPad R true (p.dock j false)) = some (S.seatPad R true (p.dock j true))
      rw [peer_pad, dock, (p.link_tip _ false).1]
      rfl

theorem pad_ends : (p.pad hd hr R hn).toSeating.ends = p.padEnds hd hr R :=
  (p.padSeat hd hr R hn).ends_eq

theorem pad_directed : (p.pad hd hr R hn).Directed := by
  intro t
  rw [p.pad_ends]
  exact p.pad_direction hd hr R t

end Unification.OmegaNetworks.Assembly.Scheme.Presentation
end

/-!
# Short records for a group of stations

A record contains the old labels, the bin numbers, and remote
addresses expressed relative to the child host. Bin zero holds the
exterior identities. A row with bin number zero is inactive.
-/

noncomputable section
namespace Unification.OmegaNetworks.Assembly.Parcel
open Coloring
open scoped Classical

variable {F : Type} {m d h k e u : ℕ}

abbrev destination (d k u : ℕ) := Format.pair (.addr d) (.pair (.addr k) (.addr u))

abbrev entry (S : Scheme F) (d k u : ℕ) :=
  Format.pair (.addr k) (.pair (.addr S.ℓ) (.vec S.e (destination d k u)))

abbrev record (S : Scheme F) (d k u : ℕ) := Format.vec u (entry S d k u)

theorem width (S : Scheme F) (d k u : ℕ) :
    (record S d k u).width = 2 ^ u * (k + (S.ℓ + 2 ^ S.e * (d + (k + u)))) := by
  simp [record, entry, destination]

abbrev Index (u e : ℕ) := Bool × B u × B e

def index (u e : ℕ) : Index u e ≃ B (u + e + 1) := Fintype.equivOfCardEq (by simp [Index, pow_succ', pow_add])

variable (S : Scheme F) (w : (record S d k u).obj)

abbrev slot (i : B u) := (w i).1
abbrev label (i : B u) := S.decode (w i).2.1
abbrev external (i : B u) (s : B S.e) := (label S w i).peer 0 s = none

def accepts (j : B k) (b : Bool) (i : B u) (s : B S.e) : Prop :=
  slot S w i ≠ 0 ∧ ((j = 0 ∧ external S w i s) ∨ (j = slot S w i ∧ b = false))

def length (j : B k) (p : Index u S.e) :=
  if accepts S w j p.1 p.2.1 p.2.2 then (label S w p.2.1).width 0 p.2.2 else 0

def link (j : B k) (p : Index u S.e) : Option (B d × B k × B (u + S.e + 1)) :=
  if 0 < length S w j p then
    let i := p.2.1
    let s := p.2.2
    if j = 0 then
      if p.1 then some (0, slot S w i, index _ _ (false, i, s)) else none
    else match (label S w i).peer 0 s with
      | none => some (0, 0, index _ _ (true, i, s))
      | some t =>
        let v := (w i).2.2 s
        some (v.1, v.2.1, index _ _ (false, v.2.2, t.2.2))
  else none

def side (p : Index u S.e) :=
  let b := (label S w p.2.1).direction 0 p.2.2
  cond p.1 (!b) b

abbrev size (j : B k) (s : B (u + S.e + 1)) := length S w j ((index _ _).symm s)

def read (j : B k) (t : ∀ s, Fin (size S w j s) → Bool) (b : Bool) (i : B u) (s : B S.e) (l : ℕ) :=
  let a := index _ _ (b, i, s)
  if h : l < size S w j a then t a ⟨l, h⟩ else false

variable [Field F]

def factor (j : B k) (t : Bool → B u → B S.e → ℕ → Bool) (i : B u) : F :=
  if slot S w i = 0 then 1 else
  if j = 0 then
    if ∀ s, external S w i s → ∀ l : Fin ((label S w i).width 0 s), t false i s l = t true i s l
      then 1 else 0
  else if j = slot S w i then (label S w i).value 0 (fun s l => t false i s l) else 1

def pattern : Pattern F d k (u + S.e + 1) where
  width := size S w
  direction _ s := side S w ((index _ _).symm s)
  peer j s := link S w j ((index _ _).symm s)
  value j t := ∏ i, factor S w j (read S w j t) i

abbrev scheme (m d h k u : ℕ) : Scheme F where
  m := m
  d := d
  h := h
  k := k
  e := u + S.e + 1
  ℓ := (record S d k u).width
  decode i := pattern S ((record S d k u).serial.symm i)

abbrev Frame (S : Scheme F) (m d h k u : ℕ) := Fmt.rows m d h (record S d k u)

def encode (r : (Frame S m d h k u).obj) : (scheme S m d h k u).format.obj :=
  fun i => ((r i).1, fun j => (record S d k u).serial ((r i).2 j))

theorem pattern_encode (r : (Frame S m d h k u).obj) (v : (scheme S m d h k u).Vtx) :
    (scheme S m d h k u).pattern (encode S r) v = pattern S ((r v.1).2 v.2.1) := by
  simp only [Scheme.pattern, scheme, encode, Equiv.symm_apply_apply]

end Unification.OmegaNetworks.Assembly.Parcel
end

/-! # Grouping a board using only the transmitted loads -/

noncomputable section
namespace Unification.OmegaNetworks.Assembly.Template.Presents
open Coloring Packing Rounds
open scoped Classical

variable {F : Type} [Field F] {x y : Wire} {D : Template F}
  {r : D.format.obj} {P : Rounds.Board F x y D.scheme.h} (p : D.Presents r P)
  {g H T a : ℕ} {L θ : ℝ} (ha : a < D.scheme.h)

local notation "n" => D.scheme.h - a
local notation "cost" => ((H : ℝ) * T / 2)

theorem group_load (v : P.V) (i : Cell a) (j : Cell n) :
    D.load (D.counter r (p.host v) (D.position a ha.le (cellIndex a i) (cellIndex n j))) =
      P.groupLoad a ha.le (v, i) j := by
  let q := (splitCell a ha.le).symm (i, j)
  have he : splitAddr P.V a ha.le (v, q) = ((v, i), j) := by simp [splitAddr, q]
  rw [show D.position a ha.le _ _ = cellIndex _ q by simp [position, q], p.load]
  unfold Rounds.Board.groupLoad push
  simp only [Function.comp_apply, ← he, (splitAddr P.V a ha.le).injective.eq_iff]
  congr! 3

structure Plan (g H T : ℕ) where
  group : P.Plan a ha.le g H T
  tag : ∀ v i, D.intervals a ha.le 1 ((H : ℝ) * T / 2) g g r (Group.embed p.host a v) (cellIndex n i) =
    intervalCode n (group.here v i).2

theorem plan (hg : 0 < g) (hH : 0 < H) (hT : 0 < T) (ok : P.Ready g H T L θ) :
    Nonempty (p.Plan ha g H T) := by
  have h : Group.Presents (D.groups a ha.le r) p.host P.adj P.adj
      (Packing.relative 1 cost (P.groupLoad a ha.le)) (D.relative 1 cost) :=
    ⟨p.live, p.closed, p.edge, p.core, fun v i j =>
      congrArg (· / ((2 : ℝ) ^ 1 * cost)) (p.group_load ha v i j)⟩
  obtain ⟨G, hG⟩ := h.grouping hg hg le_rfl (by omega) (by positivity)
    P.sym P.sym (fun _ => Finset.Subset.rfl) ok.1 ok.1 (P.groupBound ha.le ok)
  exact ⟨⟨G, hG⟩⟩

namespace Plan
variable {p ha} (G : p.Plan ha g H T)

def occurrence (i : P.diagram.V) := splitAddr P.V a ha.le (P.place i)
def col (i : P.diagram.V) := G.group.loc (occurrence (ha := ha) i).1 (occurrence (ha := ha) i).2
def row (i : P.diagram.V) := cellIndex n (occurrence (ha := ha) i).2

local notation "suffixOf" => (row (P := P) (ha := ha))

theorem one : Function.Injective (fun i => (G.col i, suffixOf i)) := by
  intro i j he
  apply P.one
  apply (splitAddr P.V a ha.le).injective
  exact Prod.ext (congrArg (fun x => x.1.1) he) ((cellIndex n).injective (congrArg Prod.snd he))

variable (hg : 0 < g) (hH : 0 < H) (hT : 0 < T) (ok : P.Ready g H T L θ)
  (hs : (P.seats : ℝ) * H * T ≤ L * (2 : ℝ) ^ (D.scheme.h - a))

abbrev cells := P.withCells hg hH hT ha ok hs G.group
abbrev bin := (G.cells hg hH hT ok hs).bin suffixOf hH

variable {R : ℕ} (hd : (4 * g) ^ 300 < H) (hR : 0 < R) (hRT : R * H ^ 2 ≤ T)
  (hx : ((wd x + wd y : ℕ) : ℝ) * H ≤ L)

abbrev input := (G.cells hg hH hT ok hs).input hd hR hRT
  ((Finset.sum_nonneg fun v _ => P.charge_nonneg v).trans ok.2.1) hx (G.bin hg hH hT ok hs)
  ((G.cells hg hH hT ok hs).bin_sq suffixOf hH G.one ok.2.1 ok.2.2.1)

end Plan
end Unification.OmegaNetworks.Assembly.Template.Presents
end

/-! # Suffix rows as read from the grouping controller -/

noncomputable section
namespace Unification.OmegaNetworks.Assembly.Template.Presents.Plan
open Coloring Packing Rounds Finset
open scoped Classical

variable {F : Type} [Field F] {x y : Wire} {D : Template F}
  {r : D.format.obj} {P : Rounds.Board F x y D.scheme.h} {p : D.Presents r P}
  {g H T a : ℕ} {L θ : ℝ} {ha : a < D.scheme.h} (G : p.Plan ha g H T)

local notation "n" => D.scheme.h - a
local notation "suffixOf" => (row (P := P) (ha := ha))
local notation "Col" => G.group.Colony

abbrev weight (c : Col) (j : B n) := push (fun v => (G.col v, suffixOf v)) P.charge (c, j)

theorem weight_at (v : P.diagram.V) : G.weight (G.col v) (suffixOf v) = P.charge v := by
  simp only [weight, push, G.one.eq_iff, sum_ite_eq', mem_univ, ite_true]

theorem weight_pos {c : Col} {j : B n} (h : 0 < G.weight c j) :
    ∃ i : P.diagram.V, G.col i = c ∧ suffixOf i = j ∧ 0 < P.charge i := by
  by_contra! hn
  refine h.not_ge (sum_nonpos fun i _ => ?_)
  split_ifs with hi
  · exact hn i (Prod.mk.inj hi).1 (Prod.mk.inj hi).2
  · rfl

theorem weight_eq (c : Col) (j : Cell n) :
    G.weight c (cellIndex n j) = if G.group.loc c.1 j = c then P.groupLoad a ha.le c.1 j else 0 := by
  have test (i : P.diagram.V) : (G.col i, suffixOf i) = (c, cellIndex n j) ↔
      G.group.loc c.1 j = c ∧ occurrence (ha := ha) i = (c.1, j) := by
    constructor
    · intro h
      have he := Prod.mk.inj h
      have eq : occurrence (ha := ha) i = (c.1, j) :=
        Prod.ext (congrArg Sigma.fst he.1) ((cellIndex n).injective he.2)
      exact ⟨by simpa only [col, eq] using he.1, eq⟩
    · rintro ⟨h, he⟩
      simp only [col, row, he, h]
  unfold weight push
  simp only [test, ite_and, sum_ite_irrel, sum_const_zero]
  split_ifs
  · apply sum_congr rfl
    intro i _
    unfold occurrence
    by_cases h : splitAddr P.V a ha.le (P.place i) = (c.1, j)
    · exact (ite_eq_left h).trans (ite_eq_left h).symm
    · exact (ite_eq_right h).trans (ite_eq_right h).symm
  · rfl

def interval (c : Col) := intervalCode n (G.group.site c).2
def labels (v : B D.scheme.m) (i : B a) :=
  D.intervals a ha.le 1 ((H : ℝ) * T / 2) g g r ((Match.rowIndex _ _).symm (v, i))

def profile (v : B D.scheme.m) (i : B a) (k : B (n + 1)) (j : B n) :=
  if labels (D := D) (r := r) (ha := ha) (H := H) (T := T) (g := g) v i j = k
  then D.load (D.counter r v (D.position a ha.le i j)) else 0

theorem profile_eq (c : Col) :
    profile (D := D) (r := r) (ha := ha) (H := H) (T := T) (g := g)
      (p.host c.1.1) (cellIndex _ c.1.2) (G.interval c) = G.weight c := by
  funext j
  obtain ⟨j, rfl⟩ := (cellIndex n).surjective j
  rw [weight_eq, profile, p.group_load ha]
  have ht := G.tag c.1 j
  change labels (D := D) (r := r) (ha := ha) (H := H) (T := T) (g := g)
    (p.host c.1.1) (cellIndex _ c.1.2) (cellIndex n j) = _ at ht
  rw [ht]
  have eq : intervalCode n (G.group.here c.1 j).2 = G.interval c ↔ G.group.loc c.1 j = c :=
    ⟨fun h => G.group.site_injective (Prod.ext rfl ((intervalCode n).injective h)),
      fun h => congrArg G.interval h⟩
  simp only [eq]

def active {q : ℕ} (f : B q → ℝ) := univ.filter (fun j => 0 < f j)

theorem active_card (hg : 0 < g) (hH : 0 < H) (hT : 0 < T) (ok : P.Ready g H T L θ)
    (hs : (P.seats : ℝ) * H * T ≤ L * (2 : ℝ) ^ n) (hθ : 0 < θ) (c : Col) :
    (active (G.weight c)).card ≤ ⌈(H : ℝ) / θ⌉₊ := by
  let s := active (G.weight c)
  have low j (hj : j ∈ s) : θ * T ≤ G.weight c j := by
    obtain ⟨v, rfl, rfl, hv⟩ := G.weight_pos (mem_filter.mp hj).2
    rw [G.weight_at]
    exact (ok.2.2.2 v).2.resolve_left hv.ne'
  have h : (s.card : ℝ) * θ * T ≤ (H : ℝ) * T := calc
    _ = ∑ _ ∈ s, θ * T := by simp [mul_assoc]
    _ ≤ ∑ j ∈ s, G.weight c j := sum_le_sum low
    _ ≤ ∑ j, G.weight c j := sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ =>
      push_nonneg _ _ P.charge_nonneg _
    _ ≤ _ := by
      unfold weight
      rw [← push_fst, push_comp]
      exact (G.cells hg hH hT ok hs).mass c
  exact Nat.cast_le.mp (((le_div_iff₀ hθ).mpr
    (le_of_mul_le_mul_right h (Nat.cast_pos.mpr hT))).trans (Nat.le_ceil _))

end Unification.OmegaNetworks.Assembly.Template.Presents.Plan
end

/-! # Merging on a loopless board preserves the full kernel -/

noncomputable section
namespace Unification.OmegaNetworks.Assembly.Template.Presents.Plan
open Coloring Packing Rounds
open scoped Classical

variable {F : Type} [Field F] {x y : Wire} {D : Template F}
  {r : D.format.obj} {P : Rounds.Board F x y D.scheme.h} {p : D.Presents r P}
  {g H T a R : ℕ} {L θ : ℝ} {ha : a < D.scheme.h} (G : p.Plan ha g H T)
  (hg : 0 < g) (hH : 0 < H) (hT : 0 < T) (ok : P.Ready g H T L θ)
  (hs : (P.seats : ℝ) * H * T ≤ L * (2 : ℝ) ^ (D.scheme.h - a))
  (hn : ∀ i, P.diagram.source i ≠ P.diagram.target i)

local notation "C" => G.cells hg hH hT ok hs
local notation "f" => G.bin hg hH hT ok hs
local notation "A" => Cells.before P

include hn in
theorem separated : (A).Separated ((C).seat f) := by
  rintro (i|j|k) e
  · have hc : G.col (P.diagram.source i) = G.col (P.diagram.target i) := congrArg Prod.fst e
    have hr : row (ha := ha) (P.diagram.source i) = row (ha := ha) (P.diagram.target i) :=
      congrArg (fun t => cellIndex _ (suffix a t)) (P.edge i).1.symm
    exact hn i (G.one (Prod.ext hc hr))
  · exact Option.some_ne_none _ (congrArg Prod.snd e)
  · exact Option.some_ne_none _ (congrArg Prod.snd e.symm)

variable (hd : (4 * g) ^ 300 < H) (hR : 0 < R) (hRT : R * H ^ 2 ≤ T) (hx : ((wd x + wd y : ℕ) : ℝ) * H ≤ L)

include hn in
theorem input_eval (neutral : ∀ v, P.diagram.arity v = 0 → ∀ t, Transcript.sample (P.diagram.table v) t = 1) :
    (G.input hg hH hT ok hs hd hR hRT hx).diagram.eval = P.diagram.eval := by
  have ne (v : (A).V) (h : (A).arity v = 0) (t : Transcript.Ports ((A).table v) → Bool) :
      Transcript.sample ((A).table v) t = 1 := by
    rcases v with i|j
    · exact neutral i h t
    · exact ((by decide : 2 ≠ 0) h).elim
  exact (Diagram.eval_pad ((C).stations f) R).trans
    (((G.separated hg hH hT ok hs hn).prune_eval ne).trans (eval_ident P.diagram))

end Unification.OmegaNetworks.Assembly.Template.Presents.Plan
end

/-!
# Tracking an exterior bit through its equality station

Each old bit keeps its original station. For a boundary bit there
are two more ends, on opposite sides of the attached identity.
-/

noncomputable section
namespace Unification.OmegaNetworks.Assembly.Parcel
open Packing Rounds
open scoped Classical

variable {F : Type} [Field F] {x y : Wire} (G : Diagram F x y)
local notation "E" => (Border.attach (ident F x y) G)

def axis : (E).End → Option Bool × G.End
  | .inl (.inl i) => (some false, .inl (.inl i))
  | .inl (.inr (.inl e)) => (none, .inl (.inr e))
  | .inl (.inr (.inr (.inl i))) => (none, .inl (.inl i))
  | .inl (.inr (.inr (.inr j))) => (some true, .inr (.inl j))
  | .inr (.inl j) => (some false, .inr (.inl j))
  | .inr (.inr (.inl e)) => (none, .inr (.inr e))
  | .inr (.inr (.inr (.inl i))) => (some true, .inl (.inl i))
  | .inr (.inr (.inr (.inr j))) => (none, .inr (.inl j))

def real : G.End → (E).End
  | .inl (.inl i) => .inl (.inr (.inr (.inl i)))
  | .inl (.inr e) => .inl (.inr (.inl e))
  | .inr (.inl i) => .inr (.inr (.inr (.inr i)))
  | .inr (.inr e) => .inr (.inr (.inl e))

def copy : Bool → slots x ⊕ slots y → (E).End
  | false, i => boundaryEnd E i
  | true, .inl i => .inr (.inr (.inr (.inl i)))
  | true, .inr j => .inl (.inr (.inr (.inr j)))

theorem axis_real (q : G.End) : axis G (real G q) = (none, q) := by rcases q with (_|_)|(_|_) <;> rfl
theorem axis_copy (b : Bool) (i : slots x ⊕ slots y) :
    axis G (copy G b i) = (some b, boundaryEnd G i) := by cases b <;> cases i <;> rfl

theorem covered (t : (E).End) : (∃ q, t = real G q) ∨ (∃ b i, t = copy G b i) := by
  rcases t with (i|e|i|j)|(j|e|i|j)
  · exact .inr ⟨false, .inl i, rfl⟩
  · exact .inl ⟨.inl (.inr e), rfl⟩
  · exact .inl ⟨.inl (.inl i), rfl⟩
  · exact .inr ⟨true, .inr j, rfl⟩
  · exact .inr ⟨false, .inr j, rfl⟩
  · exact .inl ⟨.inr (.inr e), rfl⟩
  · exact .inr ⟨true, .inl i, rfl⟩
  · exact .inl ⟨.inr (.inl j), rfl⟩

theorem axis_inj : Function.Injective (axis G) := by
  intro i j h
  rcases covered G i with ⟨_, rfl⟩|⟨_, _, rfl⟩ <;> rcases covered G j with ⟨_, rfl⟩|⟨_, _, rfl⟩ <;>
    simp only [axis_real, axis_copy, Prod.mk.injEq, reduceCtorEq, Option.some.injEq,
      (boundaryEnd G).injective.eq_iff, true_and, false_and] at h
  · rw [h]
  · rw [h.1, h.2]

theorem station_real (q : G.End) : (E).station (real G q) = Sum.inl (G.station q) := by
  rcases q with (_|_)|(_|_) <;> rfl

theorem station_copy (b : Bool) (i : slots x ⊕ slots y) : (E).station (copy G b i) = Sum.inr i := by
  cases b <;> cases i <;> rfl

theorem factor_real (v : G.V) (w : (E).End → Bool) :
    (E).weight (.inl v) (w ∘ .inl) (w ∘ .inr) =
      G.weight v (w ∘ real G ∘ .inl) (w ∘ real G ∘ .inr) := by
  unfold Diagram.weight
  apply congrArg₂ (G.table v).2.2 <;> apply congrArg <;> funext i
  · change w (.inl (Border.merge _ _ _ _ (.inl (G.src ⟨v, i⟩)))) = w (real G (.inl (G.src ⟨v, i⟩)))
    cases G.src ⟨v, i⟩ <;> rfl
  · change w (.inr (((Equiv.refl _).sumCongr ((Equiv.refl _).sumCongr (Equiv.sumComm _ _)))
      (Border.merge _ _ _ _ (.inl (G.dst ⟨v, i⟩))))) = w (real G (.inr (G.dst ⟨v, i⟩)))
    cases G.dst ⟨v, i⟩ <;> rfl

theorem factor_copy (i : slots x ⊕ slots y) (w : (E).End → Bool) :
    (E).weight (.inr i) (w ∘ .inl) (w ∘ .inr) =
      if w (copy G false i) = w (copy G true i) then 1 else 0 := by
  cases i
  · rfl
  · simp only [eq_comm (a := w (copy G false _))]
    rfl

end Unification.OmegaNetworks.Assembly.Parcel
end

/-! # Local labels and peer addresses of active rows -/

noncomputable section
namespace Unification.OmegaNetworks.Assembly.Parcel
open Rounds Packing Coloring
open scoped Classical

variable {F : Type} [Field F] {x y : Wire} {h a g H T : ℕ} {L : ℝ}
  {P : Rounds.Board F x y h} (C : Cells P a g H T L)
  {S : Scheme F} {r : S.format.obj} (p : S.Presentation r P.diagram)
  {m d k u : ℕ} (bin : P.diagram.V → Fin H) (w : (Frame S m d a k u).obj)

local notation "N" => scheme S m d a k u
local notation "out" => encode S w

abbrev rowAt (w : (Frame S m d a k u).obj) (t : B m × B a) := (w t.1).2 t.2

/-- Agreement of the transmitted rows with the original incidence
data, expressed entirely in short addresses. -/
structure Manifest where
  cell : C.A ↪ B m × B a
  number : Option (Fin H) ↪ B k
  zero : number none = 0
  rank : P.diagram.V → B u
  one : ∀ i j, 0 < P.diagram.arity i → 0 < P.diagram.arity j → C.cell i = C.cell j → rank i = rank j → i = j
  first : ∀ i, (p.vertex i).2.2 = 0
  slot_eq : ∀ i, 0 < P.diagram.arity i → slot S (rowAt w (cell (C.cell i))) (rank i) = number (some (bin i))
  pattern_eq : ∀ i, 0 < P.diagram.arity i →
    label S (rowAt w (cell (C.cell i))) (rank i) = S.pattern r (p.vertex i)
  appears : ∀ t j, slot S (rowAt w t) j ≠ 0 → ∃ i, 0 < P.diagram.arity i ∧ cell (C.cell i) = t ∧ rank i = j
  index : B m → B m → B d
  stay : ∀ v, index v v = 0
  self : ∀ v, (w v).1 0 = v
  peer : ∀ i s j t, 0 < S.width r (p.vertex i, s) → S.peer r (p.vertex i, s) = some (p.vertex j, t) →
    let v := cell (C.cell i)
    let v' := cell (C.cell j)
    ((rowAt w v (rank i)).2.2 s = (index v.1 v'.1, number (some (bin j)), rank j)) ∧
      (w v.1).1 (index v.1 v'.1) = v'.1 ∧ v.2 = v'.2

namespace Manifest
variable {C p bin w} (A : Manifest C p bin w)

abbrev address (v : P.diagram.V) := A.cell (C.cell v)
abbrev row (v : P.diagram.V) := rowAt w (A.address v)
abbrev mobile (v : P.diagram.V) := A.number (some (bin v))

theorem mobile_ne (v : P.diagram.V) : A.mobile v ≠ 0 :=
  fun h => Option.some_ne_none _ (A.number.injective (h.trans A.zero.symm))

def seat : C.Slot ↪ (N).Vtx :=
  (A.cell.prodMap A.number).trans (Equiv.prodAssoc _ _ _).toEmbedding

abbrev vertex : (C.stations bin).V ↪ (N).Vtx := (Function.Embedding.subtype _).trans A.seat
abbrev idSlot (f : Option Bool) (v : P.diagram.V) := f.elim (A.mobile v) (fun _ => 0)
def place (f : Option Bool) (v : P.diagram.V) : (N).Vtx := ((A.address v).1, (A.address v).2, A.idSlot f v)
def span (f : Option Bool) (v : P.diagram.V) (s : B S.e) : (N).Span :=
  (A.place f v, Parcel.index _ _ (f.getD false, A.rank v, s))

theorem positive {v : P.diagram.V} {s : B S.e} (hw : 0 < S.width r (p.vertex v, s)) :
    0 < P.diagram.arity v := by
  have ht : Nonempty (P.diagram.Port v) := ⟨(p.pin v).symm ⟨s, ⟨0, hw⟩⟩⟩
  simpa [Diagram.Port, Diagram.arity] using Fintype.card_pos_iff.mpr ht

theorem raw_length {v : P.diagram.V} (hv : 0 < P.diagram.arity v) (s : B S.e) :
    (label S (A.row v) (A.rank v)).width 0 s = S.width r (p.vertex v, s) := by
  rw [A.pattern_eq v hv, Scheme.width, A.first]

theorem raw_external {v : P.diagram.V} (hv : 0 < P.diagram.arity v) (s : B S.e) :
    external S (A.row v) (A.rank v) s ↔ S.peer r (p.vertex v, s) = none := by
  unfold external Scheme.peer
  rw [A.pattern_eq v hv, A.first]
  exact Option.map_eq_none_iff.symm

theorem accept {v : P.diagram.V} (hv : 0 < P.diagram.arity v) (s : B S.e) (f : Option Bool)
    (hf : f ≠ none → S.peer r (p.vertex v, s) = none) :
    accepts S (A.row v) (A.idSlot f v) (f.getD false) (A.rank v) s := by
  unfold accepts
  rw [A.slot_eq v hv]
  refine ⟨A.mobile_ne v, ?_⟩
  cases f with
  | none => exact .inr ⟨rfl, rfl⟩
  | some b => exact .inl ⟨rfl, (A.raw_external hv s).mpr (hf (Option.some_ne_none _))⟩

theorem length_eq {v : P.diagram.V} (hv : 0 < P.diagram.arity v) (s : B S.e) (f : Option Bool)
    (hf : f ≠ none → S.peer r (p.vertex v, s) = none) :
    length S (A.row v) (A.idSlot f v) (f.getD false, A.rank v, s) = S.width r (p.vertex v, s) := by
  rw [length, ite_eq_left (A.accept hv s f hf), A.raw_length hv s]

theorem width_eq {v : P.diagram.V} (hv : 0 < P.diagram.arity v) (s : B S.e) (f : Option Bool)
    (hf : f ≠ none → S.peer r (p.vertex v, s) = none) :
    (N).width out (A.span f v s) = S.width r (p.vertex v, s) := by
  rw [Scheme.width, pattern_encode]
  simpa only [span, place, pattern, size, Equiv.symm_apply_apply] using A.length_eq hv s f hf

theorem dir_eq {v : P.diagram.V} (hv : 0 < P.diagram.arity v) (s : B S.e) (f : Option Bool) :
    (N).direction out (A.span f v s) =
      cond (f.getD false) (!(S.direction r (p.vertex v, s))) (S.direction r (p.vertex v, s)) := by
  rw [Scheme.direction, pattern_encode]
  simp only [span, place, pattern, Equiv.symm_apply_apply, side]
  rw [Scheme.direction, A.first]
  exact congrArg (fun l : Pattern F _ _ _ => cond (f.getD false) (!(l.direction 0 s)) (l.direction 0 s))
    (A.pattern_eq v hv)

theorem span_inj {v v' : P.diagram.V} {s s' : B S.e} {f f' : Option Bool}
    (hv : 0 < P.diagram.arity v) (hv' : 0 < P.diagram.arity v')
    (he : A.span f v s = A.span f' v' s') : f = f' ∧ v = v' ∧ s = s' := by
  have hl : A.address v = A.address v' := congrArg (fun t : (N).Span => (t.1.1, t.1.2.1)) he
  have ht : A.idSlot f v = A.idSlot f' v' := congrArg (fun t : (N).Span => t.1.2.2) he
  obtain ⟨hb, hr⟩ := Prod.mk.inj ((Parcel.index u S.e).injective (congrArg Prod.snd he))
  have hvv := A.one _ _ hv hv' (A.cell.injective hl) (Prod.mk.inj hr).1
  refine ⟨?_, hvv, (Prod.mk.inj hr).2⟩
  cases f <;> cases f'
  · rfl
  · exact ((A.mobile_ne v) ht).elim
  · exact ((A.mobile_ne v') ht.symm).elim
  · exact congrArg some hb

private theorem split_span (i : B m) (l : B a) (j : B k) (b : Bool) (x : B u) (s : B S.e)
    (ht : 0 < (N).width out ((i, l, j), Parcel.index _ _ (b, x, s))) :
    accepts S (rowAt w (i, l)) j b x s ∧ 0 < (label S (rowAt w (i, l)) x).width 0 s := by
  have e : (N).width out ((i, l, j), Parcel.index _ _ (b, x, s)) = length S (rowAt w (i, l)) j (b, x, s) := by
    rw [Scheme.width, pattern_encode]
    simp only [pattern, size, Equiv.symm_apply_apply, rowAt]
  have h := ht.trans_eq e
  unfold length at h
  split at h
  · exact ⟨by assumption, h⟩
  · exact (lt_irrefl _ h).elim

theorem used (t : (N).Span) (ht : 0 < (N).width out t) :
    ∃ f v s, A.span f v s = t ∧ 0 < S.width r (p.vertex v, s) ∧
      (f ≠ none → S.peer r (p.vertex v, s) = none) := by
  obtain ⟨⟨i, l, j⟩, q⟩ := t
  obtain ⟨⟨b, x, s⟩, rfl⟩ := (Parcel.index u S.e).surjective q
  obtain ⟨ha, ht'⟩ := split_span i l j b x s ht
  clear ht
  obtain ⟨v, hv, he, hr⟩ := A.appears (i, l) x ha.1
  have hw : 0 < S.width r (p.vertex v, s) := by
    rw [← A.raw_length hv, hr]
    unfold row address
    rw [he]; exact ht'
  have e : A.row v = rowAt w (i, l) := congrArg (rowAt w) he
  obtain ⟨rfl, hp⟩|⟨hj, rfl⟩ := ha.2
  · refine ⟨some b, v, s, ?_, hw, fun _ => (A.raw_external hv s).mp ?_⟩
    · simp only [span, place, address, he, hr]; rfl
    · rw [e, hr]; exact hp
  · have hm : A.mobile v = j := by
      rw [show A.mobile v = slot S (A.row v) (A.rank v) from (A.slot_eq v hv).symm, e, hr]
      exact hj.symm
    refine ⟨none, v, s, ?_, hw, by simp⟩
    simp only [span, place, address, he, hr, idSlot, Option.elim_none, hm]; rfl

end Manifest
end Unification.OmegaNetworks.Assembly.Parcel
end

/-! # The address of each physical wire end after merging -/

noncomputable section
namespace Unification.OmegaNetworks.Assembly.Parcel.Manifest
open Rounds Packing Coloring
open scoped Classical

variable {F : Type} [Field F] {x y : Wire} {h a g H T : ℕ} {L : ℝ}
  {P : Rounds.Board F x y h} {C : Cells P a g H T L}
  {S : Scheme F} {r : S.format.obj} {p : S.Presentation r P.diagram}
  {m d k u : ℕ} {bin : P.diagram.V → Fin H} {w : (Frame S m d a k u).obj} (A : Manifest C p bin w)

local notation "G" => P.diagram
local notation "E" => Cells.before P
local notation "N" => scheme S m d a k u
local notation "out" => encode S w

abbrev stub (p : S.Presentation r P.diagram) (q : (G).End) := (p.toSeating.ends q).1.2

theorem old (p : S.Presentation r P.diagram) (q : (G).End) :
    (p.toSeating.ends q).1 = (p.vertex ((G).station q), stub p q) := Prod.ext (p.end_station q) rfl

theorem live (p : S.Presentation r P.diagram) (q : (G).End) : 0 < (G).arity ((G).station q) :=
  positive ((old p q) ▸ (p.toSeating.ends q).2.pos)

def destination (t : (E).End) : (N).Span :=
  let z := axis G t
  A.span z.1 ((G).station z.2) (stub p z.2)

theorem is_exposed (p : S.Presentation r P.diagram) (t : (E).End) :
    (axis G t).1 ≠ none → S.peer r (p.toSeating.ends (axis G t).2).1 = none := by
  rcases covered G t with ⟨q, rfl⟩|⟨b, i, rfl⟩
  · simp only [axis_real]; exact fun he => (he rfl).elim
  · rw [axis_copy]; exact fun _ => (p.no_peer _).mpr ⟨i, rfl⟩

theorem destination_size (t : (E).End) :
    (N).width out (A.destination t) = S.width r (p.toSeating.ends (axis G t).2).1 := by
  have h := is_exposed p t
  rw [old p] at h ⊢
  exact A.width_eq (live p _) _ _ h

def route (t : (E).End) : (N).Pin out :=
  ⟨A.destination t, (p.toSeating.ends (axis G t).2).2.cast (A.destination_size t).symm⟩

theorem route_inj : Function.Injective A.route := by
  intro i j h
  have he : A.destination i = A.destination j := congrArg Sigma.fst h
  have hi := live p (axis G i).2
  have hj := live p (axis G j).2
  obtain ⟨hd, hv, hs⟩ := A.span_inj hi hj he
  apply axis_inj G
  refine Prod.ext hd (p.toSeating.ends.injective ?_)
  have ht : (p.toSeating.ends (axis G i).2).1 = (p.toSeating.ends (axis G j).2).1 :=
    by rw [old p (axis G i).2, old p (axis G j).2, hv, hs]
  exact Sigma.ext ht ((Fin.heq_ext_iff (congrArg (S.width r) ht)).mpr
    (congrArg (fun t : (N).Pin out => t.2.val) h))

theorem route_surj : Function.Surjective A.route := by
  rintro ⟨s, j⟩
  obtain ⟨f, v, b, rfl, hw, hb⟩ := A.used s j.pos
  let q : S.Pin r := ⟨(p.vertex v, b), j.cast (A.width_eq (positive hw) b f hb)⟩
  let i := p.toSeating.ends.symm q
  have hi : p.toSeating.ends i = q := p.toSeating.ends.apply_symm_apply q
  have hv : (G).station i = v :=
    p.vertex.injective ((p.end_station i).symm.trans (congrArg (fun z : S.Pin r => z.1.1) hi))
  have hq : ∃ t, axis G t = (f, i) := by
    cases f with
    | none => exact ⟨real G i, axis_real G _⟩
    | some c =>
      obtain ⟨l, hl⟩ := (p.no_peer i).mp (by rw [hi]; exact hb (Option.some_ne_none _))
      exact ⟨copy G c l, (axis_copy G _ _).trans (Prod.ext rfl hl)⟩
  obtain ⟨t, ht⟩ := hq
  have hd : A.destination t = A.span f v b := by
    unfold destination
    rw [ht]
    dsimp only
    rw [hv, show stub p i = b from congrArg (fun z : S.Pin r => z.1.2) hi]
  refine ⟨t, Sigma.ext hd ((Fin.heq_ext_iff (congrArg ((N).width out) hd)).mpr ?_)⟩
  change (p.toSeating.ends (axis G t).2).2.val = j.val
  rw [ht, hi]; rfl

theorem location (t : (E).End) : (A.route t).1.1 = A.seat (C.seat bin ((E).station t)) := by
  change A.place _ _ = _
  rcases covered G t with ⟨i, rfl⟩|⟨b, j, rfl⟩
  · rw [axis_real, station_real]
    rfl
  · rw [axis_copy, station_copy, station_boundary]
    exact congrArg (fun k => ((A.address (portEnd G j)).1, (A.address (portEnd G j)).2, k)) A.zero.symm

theorem direction (hd : p.Directed) (t : (E).End) : (N).direction out (A.route t).1 = t.isRight := by
  rw [show (A.route t).1 = A.destination t from rfl, destination, A.dir_eq (live p _), ← old, hd]
  rcases t with (_|_|_|_)|(_|_|_|_) <;> rfl

variable (sep : (Cells.before P).Separated (C.seat bin))

def ends : (C.stations bin).End ≃ (N).Pin out :=
  sep.ends.symm.trans (Equiv.ofBijective A.route ⟨A.route_inj, A.route_surj⟩)

theorem ends_at (t : (E).End) : A.ends sep (sep.ends t) = A.route t :=
  congrArg A.route (sep.ends.symm_apply_apply t)

theorem station (t : (C.stations bin).End) :
    (A.ends sep t).1.1 = A.vertex ((C.stations bin).station t) := by
  obtain ⟨q, rfl⟩ := sep.ends.surjective t
  rw [ends_at, location, ← sep.station]
  rcases q with (_|_)|(_|_) <;> rfl

end Unification.OmegaNetworks.Assembly.Parcel.Manifest
end

/-! # Linking spans at a merged station -/

noncomputable section
namespace Unification.OmegaNetworks.Assembly.Parcel.Manifest
open Rounds Packing Coloring
open scoped Classical

variable {F : Type} [Field F] {x y : Wire} {h a g H T : ℕ} {L : ℝ}
  {P : Rounds.Board F x y h} {C : Cells P a g H T L}
  {S : Scheme F} {r : S.format.obj} {p : S.Presentation r P.diagram}
  {m d k u : ℕ} {bin : P.diagram.V → Fin H} {w : (Frame S m d a k u).obj} (A : Manifest C p bin w)

local notation "G" => P.diagram
local notation "E" => Cells.before P
local notation "N" => scheme S m d a k u
local notation "out" => encode S w

def Leads (q t : (N).Span) : Prop :=
  (N).peer out q = some t ∧ (N).arc out q = some (A.index q.1.1 t.1.1, t.1.2.2)

abbrev localLink (q : (N).Span) := ((N).pattern out q.1).peer q.1.2.2 q.2

private theorem leads_of {q t : (N).Span}
    (h : localLink (w := w) q = some (A.index q.1.1 t.1.1, t.1.2.2, t.2))
    (hn : (w q.1.1).1 (A.index q.1.1 t.1.1) = t.1.1) (hb : q.1.2.1 = t.1.2.1) :
    A.Leads q t := by
  unfold localLink at h
  unfold Leads Scheme.peer Scheme.arc Pattern.target
  rw [h]
  simp only [Option.map_some, Parcel.encode, hn, hb, and_self]

theorem local_link (f : Option Bool) (v : (G).V) (s : B S.e) :
    localLink (w := w) (A.span f v s) =
      Parcel.link S (A.row v) (A.idSlot f v) (f.getD false, A.rank v, s) := by
  unfold localLink
  rw [pattern_encode]
  simp only [span, place, pattern, Equiv.symm_apply_apply, row, rowAt]

variable {i j : P.diagram.V} {s t : B S.e}

theorem joined (hw : 0 < S.width r (p.vertex i, s)) (he : S.peer r (p.vertex i, s) = some (p.vertex j, t)) :
    A.Leads (A.span none i s) (A.span none j t) := by
  obtain ⟨hp, hn, hb⟩ := A.peer i s j t hw he
  apply A.leads_of _ hn hb
  have hi := positive hw
  have ht : ∃ d k, (label S (A.row i) (A.rank i)).peer 0 s = some (d, k, t) := by
    rw [A.pattern_eq _ hi, ← A.first i]
    obtain ⟨⟨d, k, e⟩, h₁, h₂⟩ := Option.map_eq_some_iff.mp he
    have : e = t := congrArg Prod.snd h₂
    subst e
    exact ⟨_, _, h₁⟩
  obtain ⟨l, k, hk⟩ := ht
  rw [A.local_link, Parcel.link, A.length_eq hi s none (by simp), ite_eq_left hw]
  change (if A.mobile i = 0 then _ else _) = _
  rw [ite_eq_right (A.mobile_ne i), hk]
  dsimp only
  rw [show (A.row i (A.rank i)).2.2 s = _ from hp]
  rfl

theorem exposed (hw : 0 < S.width r (p.vertex i, s)) (he : S.peer r (p.vertex i, s) = none) :
    (N).peer out (A.span (some false) i s) = none ∧
      A.Leads (A.span none i s) (A.span (some true) i s) ∧
      A.Leads (A.span (some true) i s) (A.span none i s) := by
  have hi := positive hw
  have hg := (A.raw_external hi s).mpr he
  have hn : (w (A.address i).1).1 (A.index (A.address i).1 (A.address i).1) = (A.address i).1 := by
    rw [A.stay, A.self]
  have hl (b : Option Bool) := A.length_eq hi s b (fun _ => he)
  constructor
  · change (localLink (w := w) _).map _ = _
    rw [A.local_link, Parcel.link, hl, ite_eq_left hw]
    simp [idSlot]
  constructor
  · refine A.leads_of ?_ hn rfl
    rw [A.local_link, Parcel.link, hl, ite_eq_left hw]
    change (if A.mobile i = 0 then _ else _) = _
    rw [ite_eq_right (A.mobile_ne i), hg]
    simp only [span, place, A.stay]
    rfl
  · refine A.leads_of ?_ hn rfl
    rw [A.local_link, Parcel.link, hl, ite_eq_left hw]
    simp only [idSlot, Option.elim_some, ite_true, Option.getD_some, span, place, A.stay]
    rw [show slot S (A.row i) (A.rank i) = A.mobile i from A.slot_eq i hi]
    rfl

theorem unused {q : (N).Span} (h : ¬0 < (N).width out q) : (N).peer out q = none := by
  rw [Scheme.width, pattern_encode] at h
  simp only [pattern, size] at h
  rw [Scheme.peer, pattern_encode]
  change (Parcel.link _ _ _ _).map _ = none
  unfold Parcel.link
  rw [ite_eq_right h]
  rfl

end Unification.OmegaNetworks.Assembly.Parcel.Manifest
end

/-! # Peer alignment in the merged network -/

noncomputable section
namespace Unification.OmegaNetworks.Assembly.Parcel.Manifest
open Rounds Packing Coloring
open scoped Classical

variable {F : Type} [Field F] {x y : Wire} {h a g H T : ℕ} {L : ℝ}
  {P : Rounds.Board F x y h} {C : Cells P a g H T L}
  {S : Scheme F} {r : S.format.obj} {p : S.Presentation r P.diagram}
  {m d k u : ℕ} {bin : P.diagram.V → Fin H} {w : (Frame S m d a k u).obj} (A : Manifest C p bin w)

local notation "G" => P.diagram
local notation "E" => Cells.before P
local notation "N" => scheme S m d a k u
local notation "out" => encode S w

def Bond (i j : (E).End) : Prop :=
  A.Leads (A.route i).1 (A.route j).1 ∧ A.Leads (A.route j).1 (A.route i).1 ∧
    (N).width out (A.route i).1 = (N).width out (A.route j).1 ∧
    (A.route i).2.val = (A.route j).2.val

theorem Bond.swap {i j : (E).End} (e : A.Bond i j) : A.Bond j i :=
  ⟨e.2.1, e.1, e.2.2.1.symm, e.2.2.2.symm⟩

theorem real_span (i : (G).End) :
    (A.route (real G i)).1 = A.span none ((G).station i) (stub p i) := by
  simp only [route, destination, axis_real]

theorem copy_span (b : Bool) (i : slots x ⊕ slots y) :
    (A.route (copy G b i)).1 = A.span (some b) (portEnd G i) (stub p (boundaryEnd G i)) := by
  simp only [route, destination, axis_copy, station_boundary]

theorem routed_width (i : (E).End) :
    (N).width out (A.route i).1 = S.width r (p.toSeating.ends (axis G i).2).1 :=
  A.destination_size i

theorem offset (i : (E).End) : (A.route i).2.val = (p.toSeating.ends (axis G i).2).2.val := rfl

private theorem bond_old (z : (G).E) :
    A.Bond (real G (.inl (.inr z))) (real G (.inr (.inr z))) := by
  have h := p.internal z
  have b := p.proper _ _ h.1
  have go {i j : (G).End} (he : S.peer r (p.toSeating.ends i).1 = some (p.toSeating.ends j).1) :
      A.Leads (A.route (real G i)).1 (A.route (real G j)).1 := by
    rw [old p i, old p j] at he
    rw [real_span, real_span]
    exact A.joined ((old p i) ▸ (p.toSeating.ends i).2.pos) he
  refine ⟨go h.1, go b.1, ?_, ?_⟩
  · rw [routed_width, routed_width, axis_real, axis_real]; exact b.2.1
  · rw [offset, offset, axis_real, axis_real]; exact h.2

private theorem bond_copy (i : slots x ⊕ slots y) :
    (N).peer out (A.route (copy G false i)).1 = none ∧
      A.Bond (real G (boundaryEnd G i)) (copy G true i) := by
  let q := boundaryEnd G i
  have he := (p.no_peer q).mpr ⟨i, rfl⟩
  have hw := (p.toSeating.ends q).2.pos
  rw [old p q] at he hw
  obtain ⟨h₁, h₂, h₃⟩ := A.exposed hw he
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [copy_span, ← station_boundary]; exact h₁
  · rw [real_span, copy_span, ← station_boundary]; exact h₂
  · rw [real_span, copy_span, ← station_boundary]; exact h₃
  · rw [routed_width, routed_width, axis_real, axis_copy]
  · rw [offset, offset, axis_real, axis_copy]

theorem internal (i : (E).E) : A.Bond (.inl (.inr i)) (.inr (.inr i)) := by
  rcases i with z|i|j
  · exact A.bond_old z
  · exact (A.bond_copy (.inl i)).2
  · exact ((A.bond_copy (.inr j)).2.swap A)

theorem outside (i : slots x ⊕ slots y) :
    (N).peer out (A.route (boundaryEnd E i)).1 = none := (A.bond_copy i).1

private theorem reciprocal {q t : (N).Span} (he : (N).peer out q = some t) :
    ∃ i j : (E).End, (A.route i).1 = q ∧ (A.route j).1 = t ∧ A.Bond i j ∧ i.isRight ≠ j.isRight := by
  have hq : 0 < (N).width out q := by
    by_contra hn
    rw [unused hn] at he
    contradiction
  obtain ⟨i, hi⟩ := A.route_surj ⟨q, ⟨0, hq⟩⟩
  have hw : (A.route i).1 = q := congrArg Sigma.fst hi
  rw [← hw] at he
  rcases i with (i|i)|(i|i)
  · exact (Option.some_ne_none t (he.symm.trans (A.outside (.inl i)))).elim
  · have e := A.internal i
    exact ⟨_, _, hw, Option.some.inj (e.1.1.symm.trans he), e, Bool.false_ne_true⟩
  · exact (Option.some_ne_none t (he.symm.trans (A.outside (.inr i)))).elim
  · have e := (A.internal i).swap A
    exact ⟨_, _, hw, Option.some.inj (e.1.1.symm.trans he), e, Ne.symm Bool.false_ne_true⟩

include A in
theorem proper (hd : p.Directed) : (N).Proper out := by
  intro i j he
  obtain ⟨s, t, rfl, rfl, b, hn⟩ := A.reciprocal he
  exact ⟨b.2.1.1, b.2.2.1, by rwa [A.direction hd, A.direction hd]⟩

theorem arc_eq (i : (N).Span) :
    (N).arc out i = ((N).peer out i).map (fun q => (A.index i.1.1 q.1.1, q.1.2.2)) := by
  cases h : (N).peer out i with
  | none =>
    have he := Scheme.destination (r := out) i
    rw [h, Option.map_none] at he
    exact Option.map_eq_none_iff.mp he.symm
  | some t =>
    obtain ⟨s, u, rfl, rfl, b, _⟩ := A.reciprocal h
    exact b.1.2

include A in
theorem resolved : (N).Resolved out := by
  intro v i j _ _ h
  rw [A.arc_eq, A.arc_eq]
  simpa only [Option.map_map, Function.comp_def] using
    congrArg (Option.map (fun y : (N).Vtx => (A.index v.1 y.1, y.2.2))) h

end Unification.OmegaNetworks.Assembly.Parcel.Manifest
end

/-!
# Enumerating active rows in one colony

The temporary sheet contains the label, counter and elected interval
of every suffix. The record sent to the next stage keeps only active
rows and replaces remote host names by indices.
-/

noncomputable section
namespace Unification.OmegaNetworks.Assembly.Template
open Coloring Packing Rounds
open scoped Classical

variable {F : Type} (D : Template F) (n : ℕ)

abbrev Sheet := Format.vec n (.pair (.addr D.scheme.ℓ) (.pair (.addr D.count) (.addr (n + 1))))

theorem sheet_width : (D.Sheet n).width = 2 ^ n * (D.scheme.ℓ + (D.count + (n + 1))) := by
  simp only [Sheet, Format.width_vec, Format.width_pair, Format.width_addr]
  exact congrArg (fun x => 2 ^ n * (D.scheme.ℓ + (D.count + x))) (Format.width_addr (n + 1))

namespace Sheet

variable {n} (c : (D.Sheet n).obj)

def weights (j : B n) (i : B n) := if (c i).2.2 = (c j).2.2 then D.load (c i).2.1 else 0

def list (u : ℕ) (l : B n → ℝ) (i : B n) : B u :=
  let s := Presents.Plan.active l
  if h : i ∈ s ∧ s.card ≤ 2 ^ u then Fin.castLE h.2 (s.equivFin ⟨i, h.1⟩) else 0

theorem list_inj (u : ℕ) (l : B n → ℝ) (hl : (Presents.Plan.active l).card ≤ 2 ^ u) :
    Set.InjOn (list u l) (Presents.Plan.active l) := by
  intro i hi j hj h
  let s := Presents.Plan.active l
  have he (x : B n) (hx : x ∈ s) : list u l x = Fin.castLE hl (s.equivFin ⟨x, hx⟩) :=
    dite_eq_left (show x ∈ s ∧ s.card ≤ 2 ^ u from ⟨hx, hl⟩)
  rw [he i hi, he j hj] at h
  exact congrArg Subtype.val (s.equivFin.injective ((Fin.castLE_injective hl) h))

abbrev rank (u : ℕ) (j : B n) := list u (weights D c j) j
abbrev bins (H T : ℕ) (hH : 0 < H) (j : B n) := Cells.chooseBin H T hH (weights D c j) j
abbrev slots (H : ℕ) := Nat.clog 2 (H + 1)

def number (H : ℕ) : Option (Fin H) ↪ B (slots H) :=
  ((finSuccEquiv H).symm.toEmbedding).trans (Fin.castLEEmb (Nat.le_pow_clog (by decide) _))

theorem number_none (H : ℕ) : number H none = 0 := by apply Fin.ext; rfl

def live (j : B n) := Nonempty ((D.scheme.decode (c j).1).Pin 0)

def eligible (u : ℕ) (z : B (n + 1)) (b : B u) (j : B n) : Prop :=
  live D c j ∧ (c j).2.2 = z ∧ rank D c u j = b

def find (u : ℕ) (z : B (n + 1)) (b : B u) : Option (B n) :=
  if h : ∃ j, eligible D c u z b j then some h.choose else none

theorem find_spec (u : ℕ) (z : B (n + 1)) (b : B u) (j : B n) (he : find D c u z b = some j) :
    eligible D c u z b j := by
  unfold find at he
  split at he
  · rename_i h
    rw [← Option.some.inj he]
    exact h.choose_spec
  · contradiction

variable (H T : ℕ) (hH : 0 < H) (u d : ℕ)
  (neigh : B D.scheme.d → (D.Sheet n).obj)
  (nav : B (n + 1) → B D.scheme.d → B (n + 1) → B d)

def target (j : B n) (s : B D.scheme.e) : (Parcel.destination d (slots H) u).obj :=
  match (D.scheme.decode (c j).1).peer 0 s with
  | none => (0, 0, 0)
  | some t =>
    let w := neigh t.1
    (nav (c j).2.2 t.1 (w j).2.2, number H (some (bins D w H T hH j)), rank D w u j)

def record (z : B (n + 1)) : (Parcel.record D.scheme d (slots H) u).obj := fun i =>
  match find D c u z i with
  | none => (0, 0, fun _ => (0, 0, 0))
  | some j => (number H (some (bins D c H T hH j)), (c j).1, target D c H T hH u d neigh nav j)

end Sheet

variable [Field F] (a : ℕ) (ha : a < D.scheme.h) (g H T : ℕ) (r : D.format.obj)
local notation "q" => D.scheme.h - a

def sheet (v : B D.scheme.m) (x : B a) : (D.Sheet q).obj := fun j =>
  let i := D.position a ha.le x j
  ((r.1 v).2 i, D.counter r v i, Presents.Plan.labels (D := D) (r := r) (ha := ha)
    (g := g) (H := H) (T := T) v x j)

abbrev childInput := Child.fromGroup (D.groups a ha.le r) false
abbrev binNav := Child.neighbors q g (D.childInput a ha r)
abbrev childM := D.scheme.m + ((D.scheme.h - a) + 1)
abbrev childD := Child.nextWidth (D.scheme.h - a) g D.scheme.d

def childFrame (hH : 0 < H) (u : ℕ) : (Parcel.Frame D.scheme (D.childM a) (D.childD a g) a (Sheet.slots H) u).obj :=
  let Z := D.binNav a ha g r
  let y := Match.rowIndex D.scheme.m (q + 1)
  let f := D.sheet a ha g H T r
  fun i => (Z i, fun j => Sheet.record D (f (y i).1 j) H T hH u _
    (fun s => f (D.nav r (y i).1 s) j)
    (fun l s l' => Child.index Z (y.symm ((y i).1, l)) (y.symm (D.nav r (y i).1 s, l')))
    (y i).2)

end Unification.OmegaNetworks.Assembly.Template
end
