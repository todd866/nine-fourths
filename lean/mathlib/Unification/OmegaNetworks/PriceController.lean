-- SPDX-License-Identifier: Apache-2.0
-- Adapted to the local tensor and price definitions.
import Unification.OmegaNetworks.PriceShows
import Unification.OmegaNetworks.PriceMajorants

open Unification.OmegaNetworks.Compression.Rounds

/-! Build the next host graph from a rule reading only short per-host data. -/

noncomputable section
namespace Unification.OmegaNetworks.Compression.Sphere.Print.Children
open Assembly Coloring History.Reset

abbrev Rule (e w : ℕ) := (Info e).obj → B w → (Child.Suffix (hops e) w (degree e w)).obj

def build {m e : ℕ} (w : ℕ) (f : Rule e w) (r : (Tape m e).obj) :
    (Child.Graph (m + w) (degree e w)).obj :=
  Child.build m (hops e) w (degree e w)
    ((prepare r).1, fun i => f ((prepare r).2 (Match.rowIndex m w i).1) (Match.rowIndex m w i).2)

end Unification.OmegaNetworks.Compression.Sphere.Print.Children
end

/-! Construct the short masks in parallel, apply an arbitrary rule locally,
then recover full child addresses using the parent navigation rows. -/

noncomputable section
namespace Unification.OmegaNetworks.Compression.Sphere.Print.Children
open Assembly Coloring History.Reset
open scoped Classical
variable (F : Type) [Field F] {m e w t : ℕ}

def cost (m e w : ℕ) := 2 ^ m * (100 + m + 2 ^ (1 + 2 ^ e + 12 * (2 ^ e) ^ 3 + 2 ^ w)) ^ 220

private theorem prepare_net (ht : m + 2 ^ (hops e) ≤ t) :
    Cheap F m t (Tape m e) (Query m e) prepare 210 := by
  have hm : m ≤ t := (Nat.le_add_right _ _).trans ht
  have hq : 2 ^ (hops e) ≤ t := by omega
  have he : 2 ^ e ≤ t := (Nat.pow_le_pow_right (by decide) (by simp [hops])).trans hq
  have ha : (Tape m e).width ≤ 2 ^ m * (100 + t) ^ 2 := by
    simp only [Tape, Header, Neighborhood.Rows, Format.width_pair, Format.width_vec, Format.width_addr,
      ← mul_add]
    rw [Format.width_bit, mul_one]
    apply Nat.mul_le_mul_left
    have h := Nat.mul_le_mul he hm
    ring_nf at h ⊢
    omega
  have src := Cheap.id F ha
  have g := src.fst.comp ((Neighborhood.cheap F m e 1 (by decide)).widen ht)
  have one := (g.pair src.fst).comp (Neighborhood.cheap_maskRows F hm hq he)
  have two := (g.pair g).comp (Neighborhood.cheap_maskRows F hm hq hq)
  exact (g.pair (src.snd.pair (one.pair two).zip).zip).mono (by decide)

private abbrev Suffix (e w : ℕ) := Child.Suffix (hops e) w (degree e w)

private def suffixes (f : Rule e w) (x : (Format.vec m (Info e)).obj) :
    (Format.vec (m + w) (Suffix e w)).obj :=
  fun i => f (x (Match.rowIndex m w i).1) (Match.rowIndex m w i).2

private theorem suffixes_local (f : Rule e w) :
    Install.Depends ((Format.vec (m + w) (Suffix e w)).code ∘ suffixes f ∘
      (Format.vec m (Info e)).code.symm) (Info e).width := by
  rintro ⟨i, j⟩
  let p := (Match.rowIndex m w i).1
  refine ⟨Finset.univ.image (Prod.mk p), Finset.card_image_le, fun x y he => ?_⟩
  have h : (Format.vec m (Info e)).code.symm x p = (Format.vec m (Info e)).code.symm y p := by
    apply (Info e).code.injective
    funext a
    exact (congrFun ((Format.vec m (Info e)).code.apply_symm_apply x) (p, a)).trans
      ((he (p, a) (Finset.mem_image_of_mem _ (Finset.mem_univ a))).trans
        (congrFun ((Format.vec m (Info e)).code.apply_symm_apply y) (p, a)).symm)
  exact congrArg (fun v => (Suffix e w).code (f v (Match.rowIndex m w i).2) j) h

private theorem suffixes_net (hi : 2 ^ (Info e).width ≤ t) (hd : 2 ^ (degree e w) ≤ t)
    (f : Rule e w) :
    Cheap F m t (.vec m (Info e)) (.vec (m + w) (Suffix e w)) (suffixes f) 6 := by
  let I := (Info e).width
  let D := 2 ^ w * (Suffix e w).width
  have hI : I ≤ t := (Nat.lt_pow_self (by decide : 1 < 2)).le.trans hi
  have hL : Install.localCost I ≤ 18 * t := by
    change 2 ^ I ≤ t at hi
    rw [Install.localCost, pow_succ]
    omega
  have hl : hops e + w ≤ t := (Nat.lt_pow_self (by decide : 1 < 2)).le.trans hd
  have hw : 2 ^ w ≤ t :=
    (Nat.pow_le_pow_right (by decide) (Nat.le_add_left w (hops e))).trans hd
  have hD : D ≤ t * (2 + t * (3 + t)) := by
    apply Nat.mul_le_mul hw
    simp only [Suffix, Child.Suffix, Format.width_pair, Format.width_vec, Format.width_addr]
    rw [Format.width_bit, Format.width_addr (hops e + 1)]
    exact Nat.add_le_add_left (Nat.mul_le_mul hd (by omega)) _
  refine ⟨_, (suffixes_local f).bnet F, ?_⟩
  let A := Format.vec m (Info e)
  let B := Format.vec (m + w) (Suffix e w)
  change A.width + B.width + (A.width + Install.localCost I * B.width) ≤ _
  have hb : B.width = 2 ^ m * D := by rw [Format.width_vec, pow_add, mul_assoc]
  rw [hb, show A.width = 2 ^ m * I from Format.width_vec _ _]
  calc
    _ = 2 ^ m * (I + D + (I + Install.localCost I * D)) := by ring
    _ ≤ 2 ^ m * (t + t * (2 + t * (3 + t)) + (t + 18 * t * (t * (2 + t * (3 + t))))) := by gcongr
    _ ≤ _ := by apply Nat.mul_le_mul_left; ring_nf; omega

private theorem assemble_cost (hm : m ≤ t) (hd : 2 ^ (degree e w) ≤ t) :
    Child.buildCost m (hops e) w (degree e w) ≤ 2 ^ m * (100 + t) ^ 6 := by
  have hl : hops e + w ≤ t := (Nat.lt_pow_self (by decide : 1 < 2)).le.trans hd
  have he : m + w + degree e w + hops e = m + (degree e w + degree e w) := by unfold degree hops; omega
  rw [Child.buildCost, he, pow_add, pow_add]
  calc
    _ ≤ 1000 * (2 ^ m * (t * t)) * (2 + t) * (4 + t + t) := by gcongr <;> omega
    _ ≤ _ := by ring_nf; omega

theorem build_net {m e : ℕ} (w : ℕ) (f : Rule e w) :
    Circuit F (Tape m e) (Child.Graph (m + w) (degree e w)) (build w f) (cost m e w) := by
  let b := 1 + 2 ^ e + 12 * (2 ^ e) ^ 3 + 2 ^ w
  let t := m + 2 ^ b
  have hi : (Info e).width ≤ b := by
    refine (le_of_eq ?_).trans (Nat.le_add_right (1 + 2 ^ e + 12 * (2 ^ e) ^ 3) (2 ^ w))
    simp only [Info, comparisons, Format.width_pair, Format.width_vec, hops, mul_one, pow_succ]
    rw [Format.width_bit]
    ring
  have hd : degree e w ≤ b := by
    have := Nat.lt_pow_self (n := e) (by decide : 1 < 2)
    have := Nat.lt_pow_self (n := w) (by decide : 1 < 2)
    unfold degree b
    omega
  have grow {a : ℕ} (h : a ≤ b) : 2 ^ a ≤ t :=
    (Nat.pow_le_pow_right (by decide) h).trans (Nat.le_add_left _ _)
  have ht : m + 2 ^ (hops e) ≤ t := Nat.add_le_add_left
    (Nat.pow_le_pow_right (by decide) ((Nat.le_add_right _ _).trans hd)) m
  have prep := prepare_net F ht
  have args := prep.fst.pair (prep.snd.comp (suffixes_net F (grow hi) (grow hd) f))
  obtain ⟨n, hnet, hn⟩ := args.mono (d := 219) (by decide)
  have net := hnet.comp (Child.build_net F m (hops e) w (degree e w))
  apply net.mono
  have hh := (assemble_cost (m := m) (Nat.le_add_right m (2 ^ b)) (grow hd)).trans
    (Nat.mul_le_mul_left (2 ^ m) (Nat.pow_le_pow_right (by positivity : 0 < 100 + t) (by decide : 6 ≤ 219)))
  unfold cost
  rw [add_assoc 100]
  change n + _ ≤ 2 ^ m * (100 + t) ^ 220
  rw [show 220 = 219 + 1 from rfl, pow_succ, ← mul_assoc]
  exact (show n + _ ≤ (2 ^ m * (100 + t) ^ 219) * 2 by omega).trans
    (Nat.mul_le_mul_left _ ((by decide : 2 ≤ 100).trans (Nat.le_add_right _ _)))

end Unification.OmegaNetworks.Compression.Sphere.Print.Children
end

/-! # Writing replicated trie records and their graph on one circuit -/

noncomputable section
namespace Unification.OmegaNetworks.Compression.Sphere.Print.Children
open Assembly Coloring Unification.OmegaNetworks.Compression.Sphere.Layout
open scoped Classical
variable {V : Type} {M D k d m e w : ℕ}
open Assembly.History.Reset
variable (slot : Part M D k d ↪ B w)
  (hD : D = 2 ^ d) (hd : 4 ≤ D) (hc : M ≤ D ^ k) (hb : 2 ^ (hops e) ≤ D ^ k + 1)

abbrev graphFmt (m e w : ℕ) := Child.Graph (m + w) (degree e w)

def writeCost (m e h l w : ℕ) := cost m e w +
  100 * ((input m e h l).width + (output m e h l w).width + (labels m h l w).width +
    (Tape m e).width + (graphFmt m e w).width)

variable {h l : ℕ}
local notation "A" => input m e h l
local notation "D₁" => output m e h l w
local notation "L" => labels m h l w
local notation "G" => graphFmt m e w

private theorem label_depends :
    Install.Depends ((L).code ∘ label w ∘ (A).code.symm) 1 := by
  rintro ⟨i, j, s⟩
  obtain ⟨q, hq⟩ := Match.append_pin l w s
  let p := Match.rowIndex m w i
  have eq (x : (A).pins → Bool) :
      ((L).code ∘ label w ∘ (A).code.symm) x (i, j, s) =
        Sum.elim (fun v => x (.inl (p.1, .inr (j, v)))) ((Format.addr w).code p.2) q := by
    refine (hq _ _).trans ?_
    cases q with
    | inl v => exact congrFun ((A).code.apply_symm_apply x) (.inl (p.1, .inr (j, v)))
    | inr _ => rfl
  cases q with
  | inl v =>
    refine ⟨{.inl (p.1, .inr (j, v))}, by simp, fun x y he => ?_⟩
    rw [eq, eq]
    exact he _ (by simp)
  | inr _ => exact ⟨∅, by simp, fun x y _ => (eq x).trans (eq y).symm⟩

variable (F : Type) [Field F]

private theorem join_net :
    Circuit F (.pair G L) D₁ join ((Format.pair G L).width + 2 * (D₁).width) := by
  let i : (D₁).pins → (Format.pair G L).pins
    | .inl (v, .inl j) => .inl (.inl (v, j))
    | .inl (v, .inr j) => .inr (v, j)
    | .inr (v, .inl j) => .inl (.inr (v, .inl j))
    | .inr (v, .inr (.inl j)) => .inl (.inr (v, .inr j))
    | .inr (v, .inr (.inr j)) => .inr (v, j)
  exact Circuit.project i (by rintro r (⟨v, j|j⟩ | ⟨v, j|j|j⟩) <;> rfl)

theorem write_net : Circuit F A D₁ (write slot hD hd hc hb) (writeCost m e h l w) := by
  have prep : Circuit F A (Tape m e) tape ((A).width + 2 * (Tape m e).width) := by
    apply Circuit.project («A»:=A) (D:=Tape m e) (Sum.map (fun p => (p.1, .inl p.2)) id)
    rintro r (i|i) <;> rfl
  have head : Circuit F (Tape m e) G (graph slot hD hd hc hb) (cost m e w) :=
    build_net F w (record slot hD hd hc hb)
  have body : Circuit F A L (label w) ((A).width + 34 * (L).width) := label_depends.bnet F
  exact (((prep.comp head).pair body).comp (join_net F)).mono (by
    unfold writeCost
    rw [Format.width_pair (graphFmt m e w)]
    omega)

end Unification.OmegaNetworks.Compression.Sphere.Print.Children
end

/-! # Controlled expansion of a terminal sphere configuration -/

noncomputable section
namespace Unification.OmegaNetworks.Compression.Sphere.Print.Printer.Signal
open Coloring Assembly Rounds Surface Surface.Local
open Unification.OmegaNetworks.Compression.Sphere.Layout (Alphabet Key Place Sharing item)
open scoped Classical

variable {F K N X Z J I : Type} [Field F] [Finite K] {x y : Wire} {S : Scheme F} {d ℓ M r t q D k n u j z : ℕ}
  {T b c g w σ r₀ t₀ : ℕ} {W : ℝ} {P : Input F x y S.h D T (c * b) g W}
  {Y : Alphabet P.Occupied} {s : Stage F r₀ t₀ Z P.Occupied P.grid.Seam X}
  {Q : Key.Source Y x y s} {left : Order.Exterior Q.left} {right : Order.Exterior Q.right}
  {U : Printer F K N S.m d S.h ℓ M r t q D k n u j z}
  {a : Atlas P.Occupied P.grid.Seam S.m d S.h} {π : Palette a w q}
  {β : P.Occupied ⊕ ℕ → K} {R₀ : Reference J I N P.Occupied P.grid.Seam Z X}
  {G : Record F r₀ t₀ P.Occupied P.grid.Seam K N}
  {hm : Matches R₀.world β s G} {index : ∀ v, Y.state v ↪ ℕ} {size : P.Occupied → ℕ}
  {ext : P.Occupied → Option N → Bool → ℕ} {old : P.V ↪ B S.m}
  {data : U.rows.obj} {status : (Children.Header S.m d).obj}
  (H : U.Signal Q left right a π β R₀ G hm index size ext old data status)

open Unification.OmegaNetworks.Compression.Rounds.SphereScale (Scales depth)

variable {tape : S.format.obj} {pres : S.Presentation tape P.diagram}

/-- All profiles share the same decoder. Their scalar, term and exact
physical presentation are drawn from a single terminal tape. -/
def release (keeps : Keeps Q left right pres a.coord) (hn : Nonempty P.V)
    (bound : P.FinalBounds Q σ j) (sc : Scales g σ D T j b c)
    (hr : r₀ = M * r) (ht : t₀ = M * t) (ha : r₀ = c * b) (hb : t₀ = c)
    (hM : M = SphereScale.chunks σ D) (hk : k = Sharing.allocation g σ)
    (hu : u * D ^ (Input.terminalExponent g σ) ≤ T)
    (hc : Input.terminalExponent g σ * D * T ≤ u * U.cap) (hz : depth σ D g j (c * b) < 2 ^ z) :
    U.Release pres data status (fun x y => ∑ i, s.value j (Q.init x y i)) σ := by
  apply Classical.choice
  subst r₀ t₀
  obtain ⟨G₀, B, hl, hr, cap⟩ := H.capacity bound sc ha hb hM hk hu hc hz
  have ke : Keeps Q B.rules.left B.rules.right pres a.coord := by rw [hl, hr]; exact keeps
  exact ⟨{
    I := Layout.Profile s.scene.cell s.scene.level
    finite := Input.FinalBounds.profileType _ _
    select := B.select
    coeff := Layout.Profile.sign
    term := B.term
    value := B.value
    bound := fun i => (cap i).1
    populated := fun i => B.populated i hn
    valid := B.score
    shows := fun i => B.shows i (cap i).2
    retains := fun i => B.retains i (B.frame i (cap i).2) rfl pres ke
    reciprocal := by
      intro v i hi
      simp only [H.graph] at hi ⊢
      exact H.parents.reciprocal v i hi
  }⟩

end Unification.OmegaNetworks.Compression.Sphere.Print.Printer.Signal
end

/-! # Ports and price of the weighted printer -/

noncomputable section
namespace Unification.OmegaNetworks.Compression.Sphere.Print.Printer
open Assembly Coloring Rounds
open scoped Classical

variable {F K N : Type} [Field F] [Finite K] {m d h ℓ M r t q D k n u j z : ℕ}
    (U : Printer F K N m d h ℓ M r t q D k n u j z)

abbrev before (Z : Format) := U.rows.pair ((Children.Header m d).pair Z)
abbrev after (Z : Format) := (U.rows.pair U.template.format).pair Z
abbrev volume := 2 ^ h * (2 ^ ((d + 1) * 1) * (ℓ + U.digits))

def printCost (p : Contraction.Prices F) (Z : Format) :=
  let a := p.fee (m + (d + 1) * 1) U.volume
  waveCost m d h 1 1 U.volume a U.volume a (.addr ℓ) (.addr U.digits) (.addr U.window.width) +
    4 * Children.writeCost m d h U.window.width U.childBits +
    100 * (U.rows.width + U.selectors.width + (Children.Header m d).width + Z.width + U.template.format.width)

def price (p : Contraction.Prices F) (Z : Format) := U.printCost p Z + 4 * U.selectors.width

def next {Z : Format} (x : (U.before Z).obj) (c : U.selectors.obj) : (U.after Z).obj :=
  ((x.1, U.advance x.1 x.2.1 c), x.2.2)

omit [Finite K] in
theorem arity : Processor.arity U.gate = 2 * U.window.width := by
  simp only [Processor.arity, gate, weightTable, Assembly.lookup, wd_word, Format.width_addr, two_mul]

end Unification.OmegaNetworks.Compression.Sphere.Print.Printer
end

/-! # Checking a selector tape and printing its term with its weight -/

noncomputable section
namespace Unification.OmegaNetworks.Compression.Sphere.Print.Printer
open Assembly Coloring Rounds
open scoped Classical

variable {F K N : Type} [Field F] [Finite K] {m d h ℓ M r t q D k n u j z : ℕ}
    (U : Printer F K N m d h ℓ M r t q D k n u j z)
  {Z : Format} (p : Contraction.Prices F) {s : ℕ} {L : Set (Table F)}
  (hu : 3 ≤ s) (hw : 2 * U.window.width ≤ s) (hm : m + (d + 1) * 1 ≤ p.w) (hk : U.gate ∈ L)

private abbrev A (Z : Format) := (U.before Z).pair U.selectors
private abbrev Header := Children.Header m d
private abbrev Wave := Fmt.waveIn m d h (.addr ℓ) (.addr U.digits)
private abbrev Saved (Z : Format) := U.rows.pair Z
private abbrev B₁ (Z : Format) := ((Wave U).pair (Header (m:=m) (d:=d))).pair (Saved U Z)
private abbrev B₂ (Z : Format) := U.template.format.pair (Saved U Z)

private def divide (x : (A U Z).obj) : (B₁ U Z).obj := (((x.1.1, x.2), x.1.2.1), x.1.1, x.1.2.2)
private def packTerm (x : (B₂ U Z).obj) : (U.after Z).obj := ((x.2.1, x.1), x.2.2)

omit [Finite K] in
private theorem divide_net : Circuit F (A U Z) (B₁ U Z) (divide U)
    ((A U Z).width + 2 * (B₁ U Z).width) := by
  let addr : (B₁ U Z).pins → (A U Z).pins
    | .inl (.inl (.inl i)) => .inl (.inl i)
    | .inl (.inl (.inr i)) => .inr i
    | .inl (.inr i) => .inl (.inr (.inl i))
    | .inr (.inl i) => .inl (.inl i)
    | .inr (.inr i) => .inl (.inr (.inr i))
  exact Circuit.project addr (by rintro x (((i|i)|i)|(i|i)) <;> rfl)

private theorem pack_net : Circuit F (B₂ U Z) (U.after Z) (packTerm U)
    ((B₂ U Z).width + 2 * (U.after Z).width) := by
  let addr : (U.after Z).pins → (B₂ U Z).pins
    | .inl (.inl i) => .inr (.inl i)
    | .inl (.inr i) => .inl i
    | .inr i => .inr (.inr i)
  exact Circuit.project addr (by rintro x ((i|i)|i) <;> rfl)

include hu hw hm hk in
theorem computes {I : Type*} (x : I → (U.before Z).obj) (c : I → U.selectors.obj)
    (hr : ∀ i, Fmt.Reciprocal (.vec h (.addr ℓ)) (x i).1) :
    Computes F s L ((U.before Z).pair U.selectors) (U.after Z)
      (fun i => (x i, c i)) (fun i => U.next (x i) (c i)) (fun i => U.score (x i).1 (c i))
      (U.printCost p Z) := by
  let src (i : I) : (A U Z).obj := (x i, c i)
  have ha := p.access (L:=L) hu (by omega) hm U.volume
  have h₁ : (Format.vec h (Format.pair (.addr ℓ) (.addr U.digits))).width ≤ U.volume := by
    simp only [Format.width_vec, Format.width_pair, Format.width_addr]
    exact Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_left _ (Nat.two_pow_pos _))
  have h₂ : (Format.vec h (Fmt.view d 1 (.pair (.addr ℓ) (.addr U.digits)))).width ≤ U.volume := by
    simp only [Fmt.view, Format.width_vec, Format.width_pair, Format.width_addr]
    exact le_rfl
  have hf : U.window.width + (Format.addr U.window.width).width ≤ s := by
    rw [Format.width_addr, ← two_mul]; exact hw
  have wave := computes_wave (D:=.addr U.window.width) hu (by decide : 0 < 1) (by decide : 0 < 1)
    ha ha h₁ h₂ (Surface.Local.Design.number U.window) U.tariff hf hk
    (fun i => ((x i).1, c i)) hr
  have start := Computes.of_map (L:=L) (x:=src) (Map.circuit hu (divide_net U)) (fun _ => rfl)
  have hdr := Computes.of_map (L:=L) (x:=fun i => (x i).2.1)
    (Map.circuit hu (Circuit.id F (Children.Header m d))) (fun _ => rfl)
  have keep := Computes.of_map (L:=L) (x:=fun i => ((x i).1, (x i).2.2))
    (Map.circuit hu (Circuit.id F (Saved U Z))) (fun _ => rfl)
  have draw := Map.circuit (L:=L) hu (Children.write_net (m:=m) (h:=h) (l:=U.window.width)
    U.slot U.dyadic U.large U.chunks U.degree F)
  have print := (wave.par hdr).comp (Computes.of_map draw (fun _ => rfl))
  have together := start.comp (print.par keep)
  have net := together.comp (Computes.of_map (Map.circuit hu (pack_net U)) (fun _ => rfl))
  simp only [one_mul, mul_one] at net
  refine net.mono ?_
  unfold printCost
  simp only [A, B₁, B₂, Wave, Saved, Header, before, after, Fmt.waveIn, rows, selectors, childBits, Nat.mul_one, Format.width_pair]
  omega

end Unification.OmegaNetworks.Compression.Sphere.Print.Printer
end

/-! # Summing the terms emitted by a shared printer -/

noncomputable section
namespace Unification.OmegaNetworks.Compression.Sphere.Print.Printer
open Assembly Coloring Rounds
open scoped Classical

variable {F K N : Type} [Field F] [Finite K] {m d h ℓ M r t q D k n u j z : ℕ}
    (U : Printer F K N m d h ℓ M r t q D k n u j z)
    {Z : Format} (p : Contraction.Prices F) {s : ℕ} {L : Set (Table F)}

universe v
variable {x y : Wire} {I J : Type v}
  {f : I → Val x → Val y → F} {g : J → Val x → Val y → F}
  {X : I → Val x → Val y → (U.before Z).obj} {Y : J → Val x → Val y → (U.after Z).obj}

theorem transfer (A : Selected ⟨I, f, U.before Z, X⟩ ⟨J, g, U.after Z, Y⟩ U.selectors)
    (hu : 3 ≤ s) (hw : 2 * U.window.width ≤ s) (hm : m + (d + 1) * 1 ≤ p.w) (hk : U.gate ∈ L)
    (hr : ∀ i a b, Fmt.Reciprocal (.vec h (.addr ℓ)) (X i a b).1)
    (hv : ∀ i a b c, U.score (X i a b).1 c = ((A.index i).read c).elim 0 (A.scalar i))
    (he : ∀ i a b c, U.next (X i a b) ((A.index i).write c) = Y (A.next i c) a b) :
    Transforms F s L ⟨I, f, U.before Z, X⟩ ⟨J, g, U.after Z, Y⟩ (U.price p Z) := by
  let B := I × Val x × Val y × U.selectors.obj
  let data : B → (U.before Z).obj := fun i => X i.1 i.2.1 i.2.2.1
  let choice : B → U.selectors.obj := fun i => i.2.2.2
  obtain ⟨k, hk, eval⟩ := U.computes p hu hw hm hk data choice (fun i => hr i.1 i.2.1 i.2.2.1)
  refine Transforms.of_selector hu A hk fun i a b c t => ?_
  have eq := eval (i, a, b, c) t
  dsimp only [data, choice] at eq
  change k (X i a b, c) t = _
  rw [eq, hv]
  cases h : (A.index i).read c with
  | none => simp
  | some j =>
    rw [(A.index i).valid _ _ |>.mp h]
    exact congrArg (fun v => @ite F (v = t) (Classical.propDecidable _) (A.scalar i j) 0) (he i a b j)

end Unification.OmegaNetworks.Compression.Sphere.Print.Printer
end

/-! Separate the cost of addressing hosts from the cost paid in every block. -/

noncomputable section
namespace Unification.OmegaNetworks.Compression.Sphere.Print.Printer
open Assembly Coloring Rounds Surface.Local

private theorem spare (a : Rates) : 1 + a.Y + a.Y ≤ a.Y ^ 4 := by
  have hh := a.short
  calc
    _ ≤ a.Y ^ 2 := by nlinarith
    _ ≤ _ := Nat.pow_le_pow_right (by omega) (by decide)

private theorem write_bound (a : Rates) (d l w : ℕ)
    (hd : 2 ^ d ≤ a.Y) (hl : l + w ≤ a.Y) (hw : 2 ^ w ≤ a.Y)
    (hg : 2 ^ (Children.degree d w) ≤ a.Y) (hc : 2 ^ (1 + 2 ^ d + 12 * (2 ^ d) ^ 3 + 2 ^ w) ≤ a.Y) :
    a.Host 221 (Children.writeCost a.m d a.h l w) ∧
    a.Host 10 (Children.output a.m d a.h l w).width ∧ a.Host 2 (Children.Header a.m d).width := by
  have big := a.long
  have room := spare a
  have hr : a.Host 2 (Children.Header a.m d).width := by
    simp only [Children.Header, Format.width_vec, Format.width_pair]
    rw [Format.width_bit, mul_one]
    exact (Rates.Row.hosts (Rates.big (by omega : 1 + 2 ^ d ≤ a.X))).up (by decide)
  have hin : a.Host 6 (Children.input a.m d a.h l).width := by
    rw [Format.width_pair]
    exact (a.rows d (.addr l) hd (by rw [Format.width_addr]; omega)).plus hr
  have ht : a.Host 6 (Children.Tape a.m d).width := by
    apply le_trans _ hin
    simp only [Children.Tape, Children.input, Format.width_pair, Neighborhood.Rows,
      Format.width_vec, Format.width_addr]
    gcongr
    exact Nat.le_add_right ..
  have ht' : a.Host 5 (Children.labels a.m a.h l w).width := by
    simp only [Children.labels, Format.width_vec]
    rw [Format.width_addr]
    exact Rates.Row.fan (Rates.low (by omega : l + w ≤ a.Y ^ 4)) hw
  have graph : a.Host 4 (Children.graphFmt a.m d w).width := by
    have h := Rates.Row.fan ((Rates.big (a := a) (by omega : 2 ≤ a.X)).plus
      ((Rates.big (a := a) (by omega : a.m + w + 2 ≤ a.X)).times hg)) hw
    apply le_trans _ h
    simp only [Children.graphFmt, History.Reset.Child.Graph, Neighborhood.Rows, Group.Flags,
      Format.width_pair, Format.width_vec]
    rw [Format.width_bit, Format.width_addr]
    exact le_of_eq (by ring)
  have hout : a.Host 10 (Children.output a.m d a.h l w).width := by
    have h := (graph.plus (ht'.scale 2)).up (by decide : 7 ≤ 10)
    apply le_trans _ h
    simp only [Children.output, Children.graphFmt, History.Reset.Child.Graph, Children.labels,
      Neighborhood.Rows, Format.width_pair, Format.width_vec, Format.width_addr]
    exact le_of_eq (by ring)
  have hcost : a.Host 220 (Children.cost a.m d w) :=
    Rates.Row.hosts (Rates.high (Nat.pow_le_pow_left (by omega) _))
  exact ⟨hcost.plus (((((hin.plus hout).plus ht').plus ht).plus graph).scale 100), hout, hr⟩

variable {F K N : Type} [Field F] [Finite K] {m d h ℓ M r t q D k n u j z : ℕ}
  (U : Printer F K N m d h ℓ M r t q D k n u j z)

/-- The untouched register has an additive charge independent of both width budgets. -/
theorem work_bound (p : Contraction.Prices F) (Z : Format) (X Y : ℕ)
    (hl : 1000 + 10 * m + 10 * Y ≤ X) (hw : 1 + p.w ^ p.power ≤ X)
    (hY : 10000 + 1 + p.W + U.window.width + U.labelBits + 2 ^ (d + 1) + 2 ^ U.childBits+
      2 ^ U.template.scheme.d + 2 ^ (1 + 2 ^ d + 12 * (2 ^ d) ^ 3 + 2 ^ U.childBits) ≤ Y) :
    U.price p Z ≤ 2 ^ m * X ^ 225 + 2 ^ (m + h) * Y ^ 225 + 100 * Z.width := by
  obtain ⟨hy, hW, hv, hL, hd, hc, hg, he⟩ :
      10000 ≤ Y ∧ 1 + p.W ≤ Y ∧ U.window.width ≤ Y ∧ U.labelBits ≤ Y ∧
      2 ^ (d + 1) ≤ Y ∧ 2 ^ U.childBits ≤ Y ∧ 2 ^ U.template.scheme.d ≤ Y ∧
      2 ^ (1 + 2 ^ d + 12 * (2 ^ d) ^ 3 + 2 ^ U.childBits) ≤ Y := by
    generalize 2 ^ (1 + 2 ^ d + 12 * (2 ^ d) ^ 3 + 2 ^ U.childBits) = b at hY ⊢
    generalize 2 ^ U.template.scheme.d = g,
      2 ^ U.childBits = c, 2 ^ (d + 1) = e at hY ⊢
    omega
  let a : Rates := ⟨m, h, X, Y, hy, hl⟩
  have room : 1 + Y + Y ≤ Y ^ 4 := spare a
  have hd' : 2 ^ d ≤ Y := (Nat.pow_le_pow_right (by decide) (Nat.le_succ d)).trans hd
  have hn : 2 ^ ((d + 1) * 1) ≤ Y := by simpa using hd
  have hh : 2 ^ ((d + 1) * 1) * (ℓ + U.digits) ≤ Y := by
    rw [window_width] at hv
    exact (Nat.le_mul_of_pos_left _ (by positivity)).trans hv
  have hh' : ℓ + U.digits ≤ Y := (Nat.le_mul_of_pos_left _ (by positivity)).trans hh
  have vol : a.Row 4 U.volume := Rates.low (show 2 ^ ((d + 1) * 1) * (ℓ + U.digits) ≤ Y ^ 4 by omega)
  have fee := a.fee p _ _ hn hW hw vol
  have wave := a.wave d 1 1 _ _ _ _ (.addr ℓ) (.addr U.digits) (.addr U.window.width)
    hd' hn hn vol fee vol fee (by
      rw [Format.width_addr]
      change 1 + U.window.width + U.window.width ≤ Y ^ 4
      omega)
  obtain ⟨write, out, header⟩ := write_bound a d U.window.width U.childBits hd' hL hc hg he
  have rows := a.rows d (.addr ℓ) hd' (by rw [Format.width_addr]; change ℓ ≤ Y ^ 4; omega)
  have sel : a.Host 4 U.selectors.width := by
    rw [selectors, Format.width_vec, Format.width_vec, Format.width_addr]
    exact Rates.Row.hosts (Rates.low (show U.digits ≤ Y ^ 4 by omega))
  have parts := (((rows.plus sel).plus header).plus out).scale 100
  have total := ((wave.plus (write.scale 4)).plus parts).plus (sel.scale 4)
  rw [pow_add]
  refine le_trans ?_ (Nat.add_le_add_right total (100 * Z.width))
  simp only [price, printCost]
  change _ ≤ _ + 4 * Children.writeCost m d h U.window.width U.childBits +
    100 * (U.rows.width + U.selectors.width + (Children.Header m d).width + U.template.format.width) +
    4 * U.selectors.width + 100 * Z.width
  dsimp only [a]
  exact le_of_eq (by ring)

end Unification.OmegaNetworks.Compression.Sphere.Print.Printer
end

/-!
# Constants for one controlled expansion

Only the width of the neighbor index affects the sizes of the
colorings and local lookups. This width ranges over a fixed finite
set, independently of the number of hosts and blocks.
-/

noncomputable section
namespace Unification.OmegaNetworks.Compression.Rounds.SphereScale
open Assembly Sphere Surface.Local

abbrev groupedDegree := (4 * 5) ^ 300
abbrev allot := Layout.Sharing.allocation groupedDegree 10
def cap (s : Plan) := s.C * s.D * s.M

def slope (A D M : ℕ) := (2 * A + 2) * ((D ^ 5 + 1) * (M + 1))

theorem selector_width (A D M T Q f : ℕ) (hT : T ≤ 2 ^ f) (hQ : Q ≤ 2 ^ f) :
    selectorBits A D M T Q ≤ slope A D M * (1 + f) := by
  have h (X : ℕ) (hx : X ≤ 2 ^ f) : Nat.clog 2 (X + 1) ≤ f + 1 := by
    apply (Nat.clog_le_iff_le_pow (by decide)).mpr
    rw [pow_succ]
    have := Nat.two_pow_pos f
    omega
  unfold selectorBits slope
  rw [mul_right_comm (2 * A + 2)]
  apply Nat.mul_le_mul_right
  refine (Nat.add_le_add (Nat.mul_le_mul_left A (Nat.add_le_add_left (h _ hT) _))
    (Nat.mul_le_mul_right 2 (h _ hQ))).trans ?_
  ring_nf
  omega

/-- Constant multipliers for the two dictionaries. -/
structure Reserve where
  deg : ℕ
  steps : ℕ
  waves : ℕ
  inflation : ℕ
  slope : ℕ
  digits : ℕ
  child : ℕ
  span : ℕ

namespace Reserve
variable (r : Reserve)

def motion := r.inflation * (1 + r.slope)
def window := 2 ^ (r.deg + 1) * (2 ^ (r.deg + 1) * (r.motion + r.digits))
def label := r.window + r.child
def degree := Print.Children.degree r.deg r.child
def overhead := 10001 + 2 ^ (r.deg + 1) + 2 ^ r.child + 2 ^ r.degree + 2 ^ (1 + 2 ^ r.deg + 12 * (2 ^ r.deg) ^ 3 + 2 ^ r.child)
def scale := r.overhead + 2 ^ r.span + 8 + 4 * r.waves + r.steps + 2 * r.child + r.motion + 2 * r.label +
  2 ^ r.child * r.label + 2 * r.span

end Reserve

def reserve (s : Plan) (A : ℕ) (a : Sphere.Surface.Local.Design) : Reserve :=
  let M := chunks 10 s.D
  let slot := Print.Children.Part M s.D allot s.d
  let lane := Print.Compass.FinalLane (Fin a.R) (Input.panelKeys a) M s.D allot s.d
  ⟨a.d, a.hops, a.waves, a.inflation, slope A s.D a.M, M * (a.R + 2 * (2 * s.D ^ allot)),
    Print.indexBits slot, Print.indexBits (Print.Band lane (cap s))⟩

private def skeleton (d : ℕ) : Scheme ℕ :=
  ⟨0, d, 0, 0, 0, 0, fun _ => ⟨fun _ _ => 0, fun _ _ => false, fun _ _ => none, fun _ _ => 1⟩⟩

def profile (s : Plan) (A t : ℕ) :=
  (reserve s A (Input.design (skeleton t) groupedDegree 10 s.D 0 0 0 0)).scale

private theorem fixedShape {F : Type} (S : Scheme F) (s : Plan) (A b d p l : ℕ) :
    (reserve s A (Input.design S groupedDegree 10 s.D b d p l)).scale = profile s A S.d := by
  unfold profile
  congr 1

def upper (s : Plan) (A : ℕ) := (Finset.range (s.D ^ 10 + 1)).sup (profile s A)

theorem reserve_le {F : Type} (S : Scheme F) (s : Plan) (A b d p l : ℕ) (h : 2 ^ (S.d + 1) ≤ s.D ^ 10) :
    (reserve s A (Input.design S groupedDegree 10 s.D b d p l)).scale ≤ upper s A := by
  rw [fixedShape]
  have hh := (Nat.lt_two_pow_self (n := S.d + 1)).trans_le h
  exact Finset.le_sup (Finset.mem_range.mpr (by omega))

end Unification.OmegaNetworks.Compression.Rounds.SphereScale
end

/-! # Linear bounds for the widths of the three control dictionaries -/

noncomputable section
namespace Unification.OmegaNetworks.Compression.Rounds.SphereScale.Reserve
variable (r : Reserve)

structure Fits (J : ℕ) : Prop where
  common : 10001 + 4 * r.waves + 2 ^ r.deg ≤ J
  hops : r.steps ≤ J
  child : 2 * r.child + 2 ≤ J
  parent : 2 ^ r.deg ≤ J
  contacts : 2 ^ r.child ≤ J
  degree : 2 ^ r.degree ≤ J
  span : 2 ^ r.span ≤ J
  motion : r.motion ≤ J
  labels : r.motion + 2 * r.label ≤ J
  price : r.overhead + 2 * r.label ≤ J
  station : r.motion + 2 ^ r.child * r.label + 2 * r.span + 2 * r.child + 4 ≤ J

theorem fits {J : ℕ} (h : r.scale ≤ J) : r.Fits J := by
  have ht := Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.le_succ r.deg)
  unfold scale overhead at h
  constructor <;> (try unfold overhead)
    <;> generalize 2 ^ (1 + 2 ^ r.deg + 12 * (2 ^ r.deg) ^ 3 + 2 ^ r.child) = c at *
    <;> generalize 2 ^ r.degree = y, 2 ^ r.span = x, 2 ^ r.child = t, 2 ^ (r.deg + 1) = i, 2 ^ r.deg = j at *
    <;> omega

theorem motion_bound {k e f : ℕ} (hk : k ≤ r.slope * (1 + f)) :
    r.inflation * (1 + e + k) ≤ r.motion * (1 + e + f) := by
  rw [motion, mul_assoc]
  gcongr
  rw [add_mul, one_mul]
  have h := hk.trans (Nat.mul_le_mul_left _ (by omega : 1 + f ≤ 1 + e + f))
  omega

theorem window_bound {w x f : ℕ} (hw : w ≤ r.motion * x) (hf : f ≤ x) :
    2 ^ (r.deg + 1) * (2 ^ (r.deg + 1) * (w + f * r.digits)) ≤ r.window * x := by
  unfold window
  rw [mul_assoc, mul_assoc, add_mul, mul_comm f]
  gcongr

variable {J i j x h e w : ℕ}

theorem Fits.priced {r : Reserve} (hr : r.Fits J) (hx : 0 < x)
    (hi : i ≤ r.motion * x) (hj : j ≤ r.window * x) :
    i + 2 * (j + r.child) ≤ J * x ∧ r.overhead + j + (j + r.child) ≤ J * x := by
  have h₁ := Nat.le_mul_of_pos_right r.child hx
  have h₂ := Nat.le_mul_of_pos_right r.overhead hx
  have h₃ := Nat.mul_le_mul_right x hr.labels
  have h₄ := Nat.mul_le_mul_right x hr.price
  unfold label at h₃ h₄
  rw [add_mul, mul_assoc, add_mul] at h₃ h₄
  omega

theorem Fits.transferred {r : Reserve} (hr : r.Fits J) (hx : 0 < x)
    (hi : i ≤ r.motion * x) (hj : j ≤ r.window * x) :
    i + 2 ^ r.child * (j + r.child) + 2 * (h + (r.span + e)) + 1 + 2 * r.child + (w + 1) ≤ J * (x + h + e + w) := by
  have hc : j + r.child ≤ r.label * x := by
    unfold label
    rw [add_mul]
    exact Nat.add_le_add hj (Nat.le_mul_of_pos_right _ hx)
  have hm := Nat.mul_le_mul_left (2 ^ r.child) hc
  have he := Nat.le_mul_of_pos_right (2 * r.span + 2 * r.child + 4) hx
  have hd := Nat.mul_le_mul_right x hr.station
  have hh := Nat.mul_le_mul_right (h + e + w) (show 2 ≤ J by have := hr.child; omega)
  generalize 2 ^ r.child = c at *
  simp only [mul_add, add_mul, mul_assoc] at hm he hd hh ⊢
  omega

end Unification.OmegaNetworks.Compression.Rounds.SphereScale.Reserve
end

/-! # Publishing a term of the printed expansion -/

noncomputable section
namespace Unification.OmegaNetworks.Compression
open Sphere Assembly Coloring Rounds
open scoped Classical

namespace Assembly.Template.Binning.Trial
variable {F : Type} [Field F] {x y : Wire} {D : Template F} {a H T R : ℕ} {θ L : ℝ}
  {b : D.Binning a H T R θ} {r : D.format.obj} {P : Rounds.Board F x y D.scheme.h}
  {p : D.Presents r P}

theorem centered (t : b.Trial p L) : Payload.Centered t.order := by
  intro i
  let v := Packing.portEnd t.input.diagram i
  have he := t.flag v
  have hv : ¬t.input.mobile v := t.input.ext i
  simp only [mobile, decide_eq_decide] at he
  exact not_not.mp (mt he.mpr hv)

end Assembly.Template.Binning.Trial

namespace Sphere.Print.Printer
variable {F K N : Type} [Field F] [Finite K] {x y : Wire} {S : Scheme F}
  {d ℓ M r t q D k n u j z' : ℕ}

def family (U : Printer F K N S.m d S.h ℓ M r t q D k n u j z') :
    Payload.Family S U.template.scheme U.childBits := ⟨U.split, U.outer, rfl⟩

variable {s : Rounds.Plan} {T R g e z height : ℕ} {L : ℝ}
  (U : Printer F K N S.m d S.h ℓ M r t q s.D k s.d (s.b * z) j z')
  {P : Input F x y S.h s.D T R g (10000 * L)} {tape : S.format.obj}
  {pres : S.Presentation tape P.diagram} {dir : pres.Directed}
  {data : U.rows.obj} {status : (Children.Header S.m d).obj} {f : Val x → Val y → F}

/-- The old selector tape stays with the new term until its exterior
payload has been transferred to the child hosts. -/
def publish (A : P.HostChart S tape) (radius : ℕ) (hC : Input.terminalExponent g 10 = s.C)
    (center : Payload.Centered (pres.toOrdered dir)) (old : B e → B S.ℓ)
    (metadata : (Fmt.rows S.m S.d S.h (.addr e)).obj)
    (read : ∀ v j, old ((metadata v).2 j) = (tape v).2 j)
    (fits : S.Fits tape (2 ^ S.m + wd x + wd y) height)
    (out : U.Release (P := A.normalized pres dir radius) (pres.toOrdered dir) data status f 10)
    (i : out.I) : Payload.Pending (x := x) (y := y) (U.family (S := S)) old s T L z height where
  out := {
    R := R, g := g, P := A.normalized pres dir radius, Q := out.term i
    ready := by rw [← hC]; exact out.bound i
    live := out.populated i
    r := U.advance data status (out.select.write i)
    showing := out.shows i
    fits := (out.retains i).fits fits }
  G := P.diagram
  data := tape
  initial := pres
  dir := dir
  tape := metadata
  read := read
  fits := fits
  center := center
  retains := out.retains i

end Sphere.Print.Printer
end Unification.OmegaNetworks.Compression
end

/-!
# Combining host, block and exterior costs

Fixed factors are absorbed by increasing the common exponent.
The base in the last term is independent of the label width.
-/

noncomputable section
namespace Unification.OmegaNetworks.Compression.Rounds.SphereScale
open Assembly
open BatchDescent.Phase.Poly (pow_sum)
variable {F : Type} [Field F] (S : Scheme F) (q : Contraction.Prices F) (h f N : ℕ)

local notation "P" => portBase S q h
local notation "R" => rowBase S q h f
local notation "H" => hostBase S q h f
local notation "C" => fullCost S q h f N

theorem layers : 1000 + h + q.W ≤ P ∧ P + S.ℓ + f ≤ R ∧ R + S.m + q.w ^ q.power ≤ H := by
  unfold hostBase rowBase portBase
  have := Nat.zero_le (2 ^ S.e)
  omega

theorem cost_mono {i j : ℕ} (he : i ≤ j) : C i ≤ C j := by
  have hb := layers S q h f
  have ht := Nat.zero_le (q.w ^ q.power)
  unfold fullCost
  gcongr <;> omega

theorem cost_add (i j : ℕ) : C i + C j ≤ C (max i j + 1) := by
  have hb := layers S q h f
  have ht := Nat.zero_le (q.w ^ q.power)
  have aux (x y : ℕ) (hy : 2 ≤ y) := Nat.mul_le_mul_left x (pow_sum hy i j)
  have a := aux (2 ^ S.m) H (by omega)
  have b := aux (2 ^ (S.m + S.h)) R (by omega)
  have c := aux N P (by omega)
  simp only [mul_add] at a b c
  unfold fullCost
  omega

def shortRate (J : ℕ) := J * R
def longRate (J : ℕ) := (20 * (J + 1)) * H

theorem rates_fit (J : ℕ) :
    1000 + 10 * S.m + 10 * shortRate S q h f J ≤ longRate S q h f J ∧
      1 + q.w ^ q.power ≤ longRate S q h f J := by
  have hb := layers S q h f
  have ht := Nat.zero_le (q.w ^ q.power)
  have hi := Nat.mul_le_mul_left J (show R ≤ H by omega)
  unfold shortRate longRate
  rw [mul_assoc 20, add_mul, one_mul]
  omega

private theorem inflate {n : ℕ} (h : 2 ≤ n) (c i : ℕ) : (c * n) ^ i ≤ n ^ ((c + 1) * i) := by
  rw [pow_mul n, pow_succ n c]
  exact Nat.pow_le_pow_left (Nat.mul_le_mul_right n
    (Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_left h c))) _

def exponent (J i : ℕ) := max ((20 * (J + 1) + 1) * i) (J * (J + 2) + 1) + 1

theorem price_into_cost (J i : ℕ) (v : ℕ)
    (hv : v ≤ 2 ^ S.m * J + (h + 1) * (2 * (2 ^ S.m + N))) :
    2 ^ S.m * (longRate S q h f J) ^ i + 2 ^ (S.m + S.h) * (shortRate S q h f J) ^ i + J * v ≤
      C (exponent J i) := by
  have hb := layers S q h f
  have ht := Nat.zero_le (q.w ^ q.power)
  let k := (20 * (J + 1) + 1) * i
  let j := J * (J + 2) + 1
  have hw : 2 ^ S.m * (longRate S q h f J) ^ i + 2 ^ (S.m + S.h) * (shortRate S q h f J) ^ i ≤ C k := by
    refine (Nat.add_le_add (Nat.mul_le_mul_left _ (inflate (by omega : 2 ≤ H) _ i))
      (Nat.mul_le_mul_left _ ((inflate (by omega : 2 ≤ R) J i).trans ?_))).trans (Nat.le_add_right ..)
    apply Nat.pow_le_pow_right (by omega)
    exact Nat.mul_le_mul_right i (by omega)
  have hc (n : ℕ) (hn : P ≤ n) : J * (J + 2 * (h + 1)) ≤ n ^ j := by
    have hy : h + 1 ≤ n := by omega
    have he : J + 2 * (h + 1) ≤ (J + 2) * n := by
      rw [add_mul]
      exact Nat.add_le_add (Nat.le_mul_of_pos_right _ (by omega)) (Nat.mul_le_mul_left _ hy)
    have hj : J * (J + 2) * n ≤ n ^ (J * (J + 2) + 1) := by
      simpa only [pow_one, mul_one] using inflate (by omega : 2 ≤ n) (J * (J + 2)) 1
    rw [mul_assoc] at hj
    exact (Nat.mul_le_mul_left J he).trans hj
  have he : J * v ≤ C j := calc
    _ ≤ J * (2 ^ S.m * J + (h + 1) * (2 * (2 ^ S.m + N))) := Nat.mul_le_mul_left _ hv
    _ = 2 ^ S.m * (J * (J + 2 * (h + 1))) + N * (J * (2 * (h + 1))) := by ring
    _ ≤ 2 ^ S.m * H ^ j + N * P ^ j := Nat.add_le_add (Nat.mul_le_mul_left _ (hc H (by omega)))
      (Nat.mul_le_mul_left _ ((Nat.mul_le_mul_left _ (Nat.le_add_left ..)).trans (hc P le_rfl)))
    _ ≤ _ := Nat.add_le_add_right (Nat.le_add_right ..) _
  exact (Nat.add_le_add hw he).trans (cost_add S q h f N k j)

end Unification.OmegaNetworks.Compression.Rounds.SphereScale
end

/-! # Applying a family of controlled emissions to a moved layer -/

noncomputable section
namespace Unification.OmegaNetworks.Compression.Rounds.Layer
open Assembly Coloring Sphere SphereScale
open scoped Classical
variable {F K : Type} [Field F] [Field K] [Algebra K F] {x y : Wire}
    {s : Rounds.Plan} {a T b d : ℕ} {θ L : ℝ}
    (P : Layer F x y) (B : P.template.Binning a s.D T (d * b) θ)

local notation "deg" => ((4 * 5) ^ 300 : ℕ)

section

-- Work at an arbitrary tape width to avoid expanding the recursive bound
-- on all the preceding waves when comparing input and output formats.
private abbrev Flexible (p l k r t z f : ℕ) :=
  let cfg := Input.design B.target deg 10 s.D b d p l
  Print.Printer F (Input.panelKeys cfg) (Coloring.B B.target.k) B.target.m B.target.d B.target.h
    k (chunks 10 s.D) r t cfg.R s.D
    (Sphere.Layout.Sharing.allocation deg 10) s.d (s.b * z) (p ^ l) f

variable {p l k r t z f : ℕ}
    (trials : ∀ i, B.Trial (P.presents i) L)
    (sc : Scales deg 10 s.D T (p ^ l) b d) (hK : SphereScale.Ready K 10 s.D deg (p ^ l) b d)
    (U : P.Flexible B p l k r t z f)

variable (menu : (Input.design B.target ((4 * 5) ^ 300) 10 s.D b d p l).Menu F (Coloring.B B.target.k) (Coloring.B B.target.ℓ) k)
private abbrev finished := Sphere.Surface.Local.snapshot (P.panelWorld B trials sc hK) (P.panelPort B)
  (P.panelPayload B trials) (Input.design B.target deg 10 s.D b d p l).waves menu

private abbrev Emissions := ∀ i : (P.finished B trials sc hK menu).state,
  U.Release (P := (trials i.1.1).normal (panelRadius s.D)) (trials i.1.1).order
    i.2.tape (B.status (P.data i.1.1)) ((P.finished B trials sc hK menu).eval i) 10

variable
    (releases : P.Emissions B trials sc hK U menu)
    (hC : Input.terminalExponent deg 10 = s.C)

local notation "srcPort" => P.finished B trials sc hK menu
local notation "old" => fun i => Prod.fst (menu i)
local notation "dstPort" => Payload.pending (x := x) (y := y) (U.family (S := B.target)) (old) s T L z P.height
local notation "bitsPort" => Fmt.payload B.target.m (P.groupedVolume B) P.height

private def chosen : Selected (srcPort) (dstPort) U.selectors where
  choice i := (releases i).I
  finite i := (releases i).finite
  index i := (releases i).select
  next i j := U.publish (s := s) (S := B.target) (trials i.1.1).chart (panelRadius s.D)
    hC (trials i.1.1).centered (old) i.2.tape
    (fun v w => congrArg Prod.fst (i.2.read (v, w))) ((trials i.1.1).fits (P.fits i.1.1))
    (releases i) j
  scalar i := (releases i).coeff
  expands i v w := ((releases i).value v w).symm

include releases hC in
private theorem printFin (q : Contraction.Prices F) {u : ℕ} {labels : Set (Table F)}
    (hu : 3 ≤ u) (hw : 2 * U.window.width ≤ u) (hm : B.target.m + (B.target.d + 1) * 1 ≤ q.w)
    (hk : U.gate ∈ labels) :
    Transforms F u labels (srcPort) (dstPort) (U.price q bitsPort) := by
  let sel := P.chosen B trials sc hK U menu releases hC
  refine U.transfer q (Z := bitsPort) (I := (srcPort).state) (J := (dstPort).state)
    (f := (srcPort).eval) (g := (dstPort).eval) (X := (srcPort).encode) (Y := (dstPort).encode) sel hu hw hm hk ?_ ?_ ?_
  · intro i a b
    exact (releases i).reciprocal
  · intro i a b
    exact (releases i).valid
  · intro i a b j
    rfl

end

variable [Fintype F] {p l k r t z f : ℕ} [ExpChar F p]
    (trials : ∀ i, B.Trial (P.presents i) L)
    (sc : Scales deg 10 s.D T (p ^ l) b d) (hK : SphereScale.Ready K 10 s.D deg (p ^ l) b d)
    (hF : room 10 s.D deg *(2 * depth 10 s.D deg (p ^ l) (d * b) + 1) < Fintype.card F)
    (U : P.Printer B p l k r t z f)
    (releases : P.Releases B trials sc hK hF U)
    (hC : Input.terminalExponent deg 10 = s.C)

local notation "srcPort" => P.moved B trials sc hK hF k
local notation "old" => fun i => Prod.fst (P.movedMenu B hK hF k i)
local notation "dstPort" => Payload.pending (x := x) (y := y) (U.family (S := B.target)) (old) s T L z P.height
local notation "bitsPort" => Fmt.payload B.target.m (P.groupedVolume B) P.height

include releases hC in
theorem printReleases (q : Contraction.Prices F) {u : ℕ} {labels : Set (Table F)}
    (hu : 3 ≤ u) (hw : 2 * U.window.width ≤ u) (hm : B.target.m + (B.target.d + 1) * 1 ≤ q.w)
    (hk : U.gate ∈ labels) :
    Transforms F u labels (srcPort) (dstPort) (U.price q bitsPort) :=
  P.printFin B trials sc hK U (P.movedMenu B hK hF k) releases hC q hu hw hm hk

end Unification.OmegaNetworks.Compression.Rounds.Layer
end

/-! # Printing all the states of the completed movement schedule -/

noncomputable section
namespace Unification.OmegaNetworks.Compression.Rounds.Input
open Assembly Coloring Routing.Private Sphere SphereScale Surface Surface.Local
open scoped Classical

variable {F K : Type} [Field F] [Field K] [Algebra K F] {x y : Wire}
    {g ℓ D T b d p l j : ℕ} {W : ℝ} {S : Scheme F}
    (P : Input F x y S.h D T (d * b) g W)
    {z : S.format.obj} (A : P.HostChart S z)
    (sc : Scales g ℓ D T (p ^ l) b d) (hK : Ready K ℓ D g (p ^ l) b d)
    (s : P.Occupied → Shape (probes ℓ D) b d)

local notation "world" => P.localWorld A sc hK s
local notation "Cfg" => design S g ℓ D b d p l

private def releaseCode (pres : S.Presentation z P.diagram) {tone : B S.m → ℕ} {mobile : S.Vtx → Bool}
    (h : P.Placed pres A.coord tone mobile) (hd : pres.Directed)
    {menu : (Cfg).Menu F (B S.k) (B S.ℓ) j} (c : (world).Code (Cfg).waves menu)
    {M r t k n u e : ℕ}
    (U : Print.Printer F (panelKeys Cfg) (B S.k) S.m S.d S.h j M r t (Cfg).R D k n u (p ^ l) e)
    (ha : d * b = M * r) (hb : d = M * t) (hm : U.menu = printMenu S menu ha hb)
    (status : (Print.Children.Header S.m S.d).obj)
    (loc : ∀ v, A.coord v = (A.host v.val.1, cellIndex S.h v.val.2))
    (parents : Print.Children.Shows P.adj A.host (A.graph, status)) (hn : Nonempty P.V)
    (hM : M = chunks ℓ D) (hk : k = Sphere.Layout.Sharing.allocation g ℓ)
    (hu : u * D ^ (terminalExponent g ℓ) ≤ T)
    (hc : terminalExponent g ℓ * D * T ≤ u * U.cap) (hz : depth ℓ D g (p ^ l) (d * b) < 2 ^ e) :
    U.Release pres c.tape status ((world).eval c.frame) ℓ := by
  have sig := P.printSignal A sc hK s pres h hd c U ha hb hm status loc parents
  have bd := P.panelBounds A sc hK s c.frame
  exact sig.1.release sig.2 hn bd sc ha hb rfl rfl hM hk hu hc hz

end Unification.OmegaNetworks.Compression.Rounds.Input

namespace Unification.OmegaNetworks.Compression.Rounds.Layer
open Assembly Coloring Sphere SphereScale
open scoped Classical

variable {F K : Type} [Field F] [Fintype F] [Field K] [Algebra K F] {x y : Wire}
    {s : Rounds.Plan} {a T b d : ℕ} {θ L : ℝ} {p l k r t z f : ℕ} [ExpChar F p]
    (P : Layer F x y) (B : P.template.Binning a s.D T (d * b) θ)

local notation "g" => ((4 * 5) ^ 300 : ℕ)

variable (trials : ∀ i, B.Trial (P.presents i) L)
    (sc : Scales g 10 s.D T (p ^ l) b d) (hK : SphereScale.Ready K 10 s.D g (p ^ l) b d)
    (hF : room 10 s.D g *(2 * depth 10 s.D g (p ^ l) (d * b) + 1) < Fintype.card F)
    (U : P.Printer B p l k r t z f)
    (ha : d * b = chunks 10 s.D * r) (hb : d = chunks 10 s.D * t)
    (hm : U.menu = Input.printMenu B.target (P.movedMenu B hK hF k) ha hb)
    (hC : Input.terminalExponent g 10 = s.C)
    (hLive : ∀ i, Nonempty (P.board i).V)
    (hUnits : (s.b * z) * s.D ^ s.C ≤ T)
    (hCap : s.C * s.D * T ≤ (s.b * z) * U.cap)
    (hDepth : depth 10 s.D g (p ^ l) (d * b) < 2 ^ f)

include ha hb hm hC hLive hUnits hCap hDepth

private def releases : P.Releases B trials sc hK hF U := by
  rintro ⟨⟨i, shape⟩, code⟩
  let rad := panelRadius s.D
  let tr := trials i
  let A := tr.atlas rad
  let input := tr.normal rad
  rw [← hC] at hUnits hCap
  exact input.releaseCode A sc hK shape tr.order (tr.placed rad) tr.directed_order code U ha hb hm
    (B.status (P.data i)) (fun _ => rfl) (tr.parents rad) (tr.nonempty rad (hLive i))
    rfl rfl hUnits hCap hDepth

/-- The printed diagrams carry their old exterior payload until its
transfer to the children. -/
theorem printLayer (q : Contraction.Prices F) {u : ℕ} {labels : Set (Table F)}
    (hu : 3 ≤ u) (hw : 2 * U.window.width ≤ u) (hm' : B.target.m + (B.target.d + 1) * 1 ≤ q.w)
    (hk : U.gate ∈ labels) :
    Transforms F u labels (P.moved B trials sc hK hF k)
      (Payload.pending (U.family (S := B.target)) (fun i => (P.movedMenu B hK hF k i).1) s T L z P.height)
      (U.price q (Fmt.payload B.target.m (P.groupedVolume B) P.height)) := by
  let out := P.releases B trials sc hK hF U ha hb hm hC hLive hUnits hCap hDepth
  exact P.printReleases B trials sc hK hF U out hC q hu hw hm' hk

end Unification.OmegaNetworks.Compression.Rounds.Layer
end

/-! # Movement and printing costs of a grouped concentration -/

noncomputable section
namespace Unification.OmegaNetworks.Compression.Rounds
open Assembly Coloring SphereScale

def SphereScale.costExponent (J : ℕ) := max (exponent (J + 1) 218) (exponent (J + 1) 225) + 1

namespace Layer
variable {F : Type} [Field F] {x y : Wire} {s : Plan} {a T b d p l k r t z f J : ℕ} {θ : ℝ}
  (P : Layer F x y) (B : P.template.Binning a s.D T (d * b) θ)
  (q : Contraction.Prices F) (U : P.Printer B p l k r t z f)
local notation "S" => B.target
local notation "Cfg" => Input.design (S) ((4 * 5) ^ 300) 10 s.D b d p l
local notation "Z" => Fmt.payload B.target.m (P.groupedVolume B) P.height

theorem programCost_bound (hJ : 10001 + 4 * (Cfg).waves + 2 ^ (S).d ≤ J)
    (hC : (Cfg).inflation * (1 + (S).ℓ + k) ≤ J * (1 + (S).ℓ + f))
    (hU : 10000 + 1 + U.window.width + U.labelBits + 2 ^ ((S).d + 1) + 2 ^ U.childBits+
      2 ^ U.template.scheme.d + 2 ^ (1 + 2 ^ (S).d + 12 * (2 ^ (S).d) ^ 3 + 2 ^ U.childBits) ≤ J * (1 + (S).ℓ + f)) :
    (Cfg).work q (S).ℓ k (P.panelPort B) + U.price q Z ≤
      fullCost (S) q P.height f (wd x + wd y) (costExponent J) := by
  let n := J + 1
  let X := longRate (S) q P.height f n
  let Y := shortRate (S) q P.height f n
  obtain ⟨hx, hw⟩ := rates_fit (S) q P.height f n
  obtain ⟨hp, hr, _⟩ := layers (S) q P.height f
  have hy : 1 + q.W + J * (1 + (S).ℓ + f) ≤ Y := by
    have he := Nat.mul_le_mul_left J (show 1 + (S).ℓ + f ≤ rowBase (S) q P.height f by omega)
    unfold Y shortRate n
    rw [add_mul, one_mul]
    omega
  have hb : 8 + 4 * (Cfg).waves ≤ n ∧ 1 + 2 ^ (S).d ≤ n ∧ 100 ≤ n := by
    generalize 2 ^ (S).d = v at hJ ⊢
    unfold n
    omega
  let w := (P.height + 1) * (2 * (2 ^ (S).m + (wd x + wd y)))
  have hz : (Z).width ≤ w := by
    unfold w groupedVolume
    rw [← add_assoc (2 ^ (S).m)]
    exact Fmt.width_payload ..
  have hp' : (P.panelPort B).width ≤ 2 ^ (S).m * n + w := by
    rw [panelPort, Format.width_pair, Template.Binning.Flags, Format.width_vec,
      Format.width_pair, Format.width_vec, Format.width_bit, mul_one]
    exact Nat.add_le_add (Nat.mul_le_mul_left _ hb.2.1) hz
  have hmove := (Cfg).work_bound q (S).ℓ k (P.panelPort B) X Y hx
    ((Nat.le_add_right ..).trans hy) hw (hC.trans ((Nat.le_add_left ..).trans hy))
  have hprint := U.work_bound q Z X Y hx hw (by omega)
  have hh (i v c) (hv : v ≤ 2 ^ (S).m * n + w) (hc : c ≤ n) :
      2 ^ (S).m * X ^ i + 2 ^ ((S).m + (S).h) * Y ^ i + c * v ≤
        fullCost (S) q P.height f (wd x + wd y) (exponent n i) :=
    (Nat.add_le_add_left (Nat.mul_le_mul_right _ hc) _).trans
      (price_into_cost (S) q P.height f (wd x + wd y) n i v hv)
  exact (Nat.add_le_add (hmove.trans (hh 218 _ _ hp' hb.1))
    (hprint.trans (hh 225 _ _ (hz.trans (Nat.le_add_left ..)) hb.2.2))).trans
      (cost_add (S) q P.height f (wd x + wd y) _ _)

end Layer
end Unification.OmegaNetworks.Compression.Rounds
end

/-! # Executing a local concentration with one shared dictionary -/

noncomputable section
namespace Unification.OmegaNetworks.Compression.Rounds.Layer
open Assembly Coloring Sphere SphereScale
open scoped Classical
variable {F K : Type} [Field F] [Fintype F] [Field K] [Algebra K F] {x y : Wire}
    {s : Rounds.Plan} {a T b d : ℕ} {θ L : ℝ} {p l k r t z f : ℕ} [ExpChar F p]
    (P : Layer F x y) (B : P.template.Binning a s.D T (d * b) θ)

local notation "g" => ((4 * 5) ^ 300 : ℕ)
local notation "Cfg" => Input.design B.target g 10 s.D b d p l
variable (trials : ∀ i, B.Trial (P.presents i) L)
    (sc : Scales g 10 s.D T (p ^ l) b d) (hK : SphereScale.Ready K 10 s.D g (p ^ l) b d)
    (hF : room 10 s.D g *(2 * depth 10 s.D g (p ^ l) (d * b) + 1) < Fintype.card F)
    (U : P.Printer B p l k r t z f) (q : Contraction.Prices F)
local notation "A" => U.family (S := B.target)

def sphereCalls := insert ((A).gate (P.height + 1) (fun i => (P.movedMenu B hK hF k i).1))
  (insert U.gate (P.motionCalls B sc hK hF k))

theorem card_sphereCalls : (P.sphereCalls B sc hK hF U).card ≤ (Cfg).waves + 3 :=
  (Finset.card_insert_le ..).trans (Nat.succ_le_succ
    ((Finset.card_insert_le ..).trans (Nat.succ_le_succ (P.card_motionCalls B sc hK hF k))))

def sphereCost := (Cfg).work q B.target.ℓ k (P.panelPort B) +
  U.price q (Fmt.payload B.target.m (P.groupedVolume B) P.height) +
    Payload.price A P.height q (P.motionWidth B p l k) (wd x + wd y)

theorem executeSphere (ha : d * b = chunks 10 s.D * r) (hb : d = chunks 10 s.D * t)
    (hm : U.menu = Input.printMenu B.target (P.movedMenu B hK hF k) ha hb)
    (hC : Input.terminalExponent g 10 = s.C)
    (hLive : ∀ i, Nonempty (P.board i).V)
    (hUnits : (s.b * z) * s.D ^ s.C ≤ T)
    (hCap : s.C * s.D * T ≤ (s.b * z) * U.cap)
    (hDepth : depth 10 s.D g (p ^ l) (d * b) < 2 ^ f)
    (hi : initialChoices 10 s.D b d ≤ 2 ^ k)
    (hk : Surface.Local.Frame.budget F (Cfg).chart (Cfg).g (Cfg).H (Cfg).M (Cfg).D (Cfg).U ≤ 2 ^ k)
    (w : ℕ) (hw : (Cfg).arity B.target.ℓ k ≤ w) (hw' : 2 * U.window.width ≤ w)
    (hw'' : (A).arity (P.height + 1) (P.motionWidth B p l k) ≤ w)
    (hp : B.target.m + (Cfg).hops ≤ q.w)
    (hp' : U.template.scheme.m + U.childBits + P.height + 2 ≤ q.w) :
    Transforms F w (↑(P.sphereCalls B sc hK hF U)) (P.masked B trials (panelRadius s.D))
      (Contraction.publication U.template s T L z P.height) (P.sphereCost B U q) := by
  let W : Set (Table F) := P.sphereCalls B sc hK hF U
  have hu : 3 ≤ w := (Nat.le_add_right ..).trans hw
  have hq : B.target.m + (B.target.d + 1) * 1 ≤ q.w :=
    (Nat.add_le_add_left (Nat.mul_le_mul_left _ (Nat.succ_le_succ (Nat.zero_le _))) _).trans hp
  have pos : 1 ≤ B.target.m := by
    change 1 ≤ P.template.scheme.m + (P.template.scheme.h - a + 1)
    omega
  have h₀ := P.moveLayer B trials sc hK hF q (labels := W) hi hk hp hw
    (fun _ h => Finset.mem_insert_of_mem (Finset.mem_insert_of_mem h))
  have h₁ := P.printLayer B trials sc hK hF U ha hb hm hC hLive hUnits hCap hDepth q (labels := W)
    hu hw' hq (Finset.mem_insert_of_mem (Finset.mem_insert_self ..))
  have h₂ := Payload.transfer (x := x) (y := y) A (fun i => (P.movedMenu B hK hF k i).1) s T L z P.height q
    (labels := W) hu hw'' (Finset.mem_insert_self ..) pos (Nat.le_add_right ..) hp'
  exact (h₀.comp h₁).comp h₂

end Unification.OmegaNetworks.Compression.Rounds.Layer
end

/-! # Common bounds for every reachable diagram in a layer -/

noncomputable section
namespace Unification.OmegaNetworks.Compression.Rounds.Layer
open Assembly Coloring Sphere SphereScale
open scoped Classical
variable {F : Type} [Field F] {x y : Wire} {s : Rounds.Plan} {a T b d : ℕ} {θ : ℝ}
    (P : Layer F x y) (B : P.template.Binning a s.D T (d * b) θ)
    {p l k r t z f : ℕ} (U : P.Printer B p l k r t z f)
local notation "S" => B.target
local notation "e" => P.motionWidth B p l k
local notation "Cfg" => Input.design B.target ((4 * 5) ^ 300 : ℕ) 10 s.D b d p l

structure Limits (J : ℕ) : Prop where
  common : 10001 + 4 * (Cfg).waves + 2 ^ (S).d ≤ J
  hops : (Cfg).hops ≤ J
  child : 2 * U.childBits + 2 ≤ J
  parent : 2 ^ (S).d ≤ J
  contacts : 2 ^ U.childBits ≤ J
  degree : 2 ^ U.template.scheme.d ≤ J
  span : 2 ^ U.template.scheme.e ≤ J
  labels : U.template.scheme.ℓ + U.template.count + e ≤ J * (1 + (S).ℓ + f)
  move : (Cfg).inflation * (1 + (S).ℓ + k) ≤ J * (1 + (S).ℓ + f)
  print : 10000 + 1 + U.window.width + U.labelBits + 2 ^ ((S).d + 1) + 2 ^ U.childBits+
    2 ^ U.template.scheme.d + 2 ^ (1 + 2 ^ (S).d + 12 * (2 ^ (S).d) ^ 3 + 2 ^ U.childBits) ≤ J * (1 + (S).ℓ + f)
  ship : (U.family («S» := S)).arity (P.height + 1) e ≤ fullArity S P.height f J

private theorem budgeted (cfg : Sphere.Surface.Local.Design) (label sel start finish : ℕ)
    (begin : start = cfg.entryWidth label sel)
    (fits : cfg.inflation * (1 + label + sel) ≤ finish) :
    cfg.widthAt start sel cfg.waves ≤ finish := by
  rw [begin]
  exact (cfg.last_fits label sel).trans ((cfg.arity_bound label sel).trans fits)

set_option exponentiation.threshold 300 in
theorem limits {A J : ℕ} (hd : P.template.scheme.d ≤ 4) (hJ : upper s A ≤ J)
    (hc : U.cap = cap s) (hk : k ≤ slope A s.D (Cfg).M * (1 + f)) : P.Limits B U J := by
  let R := reserve s A Cfg
  have h := R.fits ((reserve_le S s A b d p l (B.nav_bound hd)).trans hJ)
  let X := 1 + (S).ℓ + f
  have hX : 0 < X := by unfold X; omega
  have hm : (Cfg).inflation * (1 + (S).ℓ + k) ≤ R.motion * X := R.motion_bound hk
  have hw : e ≤ R.motion * X :=
    budgeted Cfg (S).ℓ k (Input.panelQuery S ((4 * 5) ^ 300 : ℕ) 10 s.D b d p l k).width (R.motion * X)
      (panelWidth_eq S _ _ _ _ _ _ _ _) hm
  have hw' : U.window.width ≤ R.window * X := by
    rw [U.window_width, mul_one]
    have he : U.digits = f * R.digits := mul_assoc ..
    rw [he]
    exact R.window_bound hw (by unfold X; omega)
  obtain ⟨hlabel, hprice⟩ := h.priced hX hw hw'
  have hspan : U.template.scheme.e = R.span := by
    change Print.indexBits (Print.Band U.lane U.cap) = _
    rw [hc]
    rfl
  refine ⟨h.common, h.hops, h.child, h.parent, h.contacts, h.degree, hspan.symm ▸ h.span,
    ?_, hm.trans (Nat.mul_le_mul_right X h.motion), ?_, ?_⟩
  · change U.labelBits + U.labelBits + e ≤ J * X
    rw [←two_mul, add_comm]
    exact hlabel
  · have rearrange (v w x y g h i : ℕ) :
        10000 + 1 + v + w + x + y + g + h ≤ i ↔ 10001 + x + y + g + h + v + w ≤ i := by omega
    rw [rearrange]
    exact hprice
  · rw [Payload.Family.width]
    have hs := h.transferred (h := (S).h) («e» := (S).e) (w := P.height) hX hw hw'
    unfold Payload.Family.depth
    rw [hspan, fullArity, show 1 + (S).ℓ + (S).e + (S).h + P.height + f = X + (S).h + (S).e + P.height by unfold X; omega]
    exact hs

end Unification.OmegaNetworks.Compression.Rounds.Layer
end

/-! # Total cost of running the three parts of the controller -/

noncomputable section
namespace Unification.OmegaNetworks.Compression.Rounds.Layer
open Assembly Sphere SphereScale
open scoped Classical
variable {F K : Type} [Field F] [Fintype F] [Field K] [Algebra K F] {x y : Wire}
    {s : Rounds.Plan} {a T b d : ℕ} {θ L : ℝ} {p l k r t z f : ℕ} [ExpChar F p]
    (P : Layer F x y) (B : P.template.Binning a s.D T (d * b) θ)

local notation "g" => ((4 * 5) ^ 300 : ℕ)
local notation "Cfg" => Input.design B.target g 10 s.D b d p l
variable (trials : ∀ i, B.Trial (P.presents i) L)
    (sc : Scales g 10 s.D T (p ^ l) b d) (hK : SphereScale.Ready K 10 s.D g (p ^ l) b d)
    (hF : room 10 s.D g *(2 * depth 10 s.D g (p ^ l) (d * b) + 1) < Fintype.card F)
    (U : P.Printer B p l k r t z f) (q : Contraction.Prices F)
local notation "A" => U.family (S := B.target)
local notation "v" => fullCost B.target q P.height f (wd x + wd y)

theorem executePriced (ha : d * b = chunks 10 s.D * r) (hb : d = chunks 10 s.D * t)
    (hm : U.menu = Input.printMenu B.target (P.movedMenu B hK hF k) ha hb)
    (hC : Input.terminalExponent g 10 = s.C)
    (hLive : ∀ i, Nonempty (P.board i).V)
    (hUnits : (s.b * z) * s.D ^ s.C ≤ T)
    (hCap : s.C * s.D * T ≤ (s.b * z) * U.cap)
    (hDepth : depth 10 s.D g (p ^ l) (d * b) < 2 ^ f)
    (hi : initialChoices 10 s.D b d ≤ 2 ^ k)
    (hk : Surface.Local.Frame.budget F (Cfg).chart (Cfg).g (Cfg).H (Cfg).M (Cfg).D (Cfg).U ≤ 2 ^ k)
    {J J' E : ℕ} (h : P.Limits B U J)
    (hp : Payload.price A P.height q (P.motionWidth B p l k) (wd x + wd y) ≤ v E)
    (hsize : max (costExponent J) E + 1 ≤ J') (hJ : J ≤ J') (hw : B.target.m + P.height + J' ≤ q.w) :
    Transforms F (fullArity B.target P.height f J') (↑(P.sphereCalls B sc hK hF U))
      (P.masked B trials (panelRadius s.D)) (Contraction.publication U.template s T L z P.height) (v J') := by
  let w := fullArity B.target P.height f J'
  have ht : J * (1 + B.target.ℓ + f) ≤ w := Nat.mul_le_mul hJ (by omega)
  have h₀ := ((Cfg).arity_bound B.target.ℓ k).trans (h.move.trans ht)
  have h₁ : 2 * U.window.width ≤ w := by
    have he := h.labels.trans ht
    change U.window.width + U.childBits + (U.window.width + U.childBits) + P.motionWidth B p l k ≤ w at he
    omega
  have h₂ := h.ship.trans (show fullArity B.target P.height f J ≤ w from Nat.mul_le_mul_right _ hJ)
  have hg : B.target.m + (Cfg).hops ≤ q.w :=
    (Nat.add_le_add (Nat.le_add_right ..) (h.hops.trans hJ)).trans hw
  have hf : U.template.scheme.m + U.childBits + P.height + 2 ≤ q.w := by
    have := h.child
    change B.target.m + U.childBits + U.childBits + P.height + 2 ≤ q.w
    omega
  have exec := P.executeSphere B trials sc hK hF U q ha hb hm hC hLive hUnits hCap hDepth hi hk w h₀ h₁ h₂ hg hf
  have hc := P.programCost_bound B q U h.common h.move h.print
  exact exec.mono ((Nat.add_le_add hc hp).trans ((cost_add ..).trans (cost_mono _ _ _ _ _ hsize)))

end Unification.OmegaNetworks.Compression.Rounds.Layer
end

/-! # Building the common template before selecting a branch -/

noncomputable section
namespace Unification.OmegaNetworks.Compression.Rounds.Layer
open Assembly Sphere SphereScale
variable {F K : Type} [Field F] [Field K] [Fintype F] [Algebra K F] {x y : Wire}
    {s : Rounds.Plan} {a T b d p l k r t z f : ℕ} [ExpChar F p] {θ : ℝ}
    (P : Layer F x y) (B : P.template.Binning a s.D T (d * b) θ)
    (sc : Scales ((4 * 5) ^ 300) 10 s.D T (p ^ l) b d)
    (hK : SphereScale.Ready K 10 s.D ((4 * 5) ^ 300) (p ^ l) b d)
    (hF : room 10 s.D ((4 * 5) ^ 300) *(2 * depth 10 s.D ((4 * 5) ^ 300) (p ^ l) (d * b) + 1) < Fintype.card F)

include sc in
theorem setupPrinter (ha : d * b = chunks 10 s.D * r) (hb : d = chunks 10 s.D * t)
    (hd : P.template.scheme.d ≤ 4) (hz : 0 < s.b * z) :
    ∃ U : P.Printer B p l k r t z f, U.cap = cap s ∧
      U.menu = Input.printMenu B.target (P.movedMenu B hK hF k) ha hb := by
  have hlarge : 4 ≤ s.D := (by decide : 4 ≤ 10000000).trans sc.bound
  have aux (g S : ℕ) : 10 ≤ Layout.Sharing.allocation g S := by as_aux_lemma => exact Nat.le_add_left ..
  have he : 10 ≤ allot := aux _ _
  have hn : 2 ^ ((B.target.d + 1) * 1) ≤ s.D ^ allot + 1 := by
    rw [mul_one]
    exact ((B.nav_bound hd).trans (Nat.pow_le_pow_right sc.Dpos he)).trans (Nat.le_succ _)
  exact ⟨⟨Input.printMenu B.target (P.movedMenu B hK hF k) ha hb, rfl, hlarge, sc.chunks_le, hn, cap s, hz⟩, rfl, rfl⟩

end Unification.OmegaNetworks.Compression.Rounds.Layer
end

/-!
# Uniform controlled concentration

One template and one finite dictionary suffice simultaneously for
all branches of the grouped layer. Their growth bounds are independent
of the number of hosts or blocks. The only use of the field size
in the address width is through its binary logarithm.
-/

noncomputable section
namespace Unification.OmegaNetworks.Compression.Rounds.SphereScale
open Assembly Sphere
open scoped Classical
local notation "g" => ((4 * 5) ^ 300 : ℕ)

private theorem depth_le (ℓ D n t : ℕ) : t ≤ room ℓ D n * (2 * t + 1) := by
  have hr : 0 < room ℓ D n := by unfold room slots; positivity
  exact (show t ≤ 2 * t + 1 by omega).trans (Nat.le_mul_of_pos_left _ hr)

private theorem card_capacity (n d : ℕ) : n + 3 ≤ 10001 + 4 * n + d := by omega

theorem controlled (K : Type) [Field K] (s : Plan)
    (hC : s.C = Input.terminalExponent g 10) (p l b : ℕ) :
    ∃ A J, Controlled K s p l b A J := by
  obtain ⟨A, hA⟩ := selector_bound g 10 s.D (p ^ l) b
  let M := upper s A
  obtain ⟨E, hE⟩ := Payload.price_bound M
  let J := max M (max (costExponent M) E + 1)
  have hJ : M ≤ J := le_max_left ..
  refine ⟨A, J, ?_⟩
  intro F _ _ _ _ T d f z sc hK hF₀ hT hF₁ hz hUnits hT' x y P a θ L B trials q hLive hd hw
  obtain ⟨hr, hi, hk, _⟩ := hA sc F
  let k := selectorBits A s.D (room 10 s.D g) T (Nat.card F)
  have hF := hr.trans_le hF₀
  have hDepth : depth 10 s.D g (p ^ l) (d * b) < 2 ^ f :=
    (depth_le _ _ _ _).trans_lt (hF.trans_le hF₁)
  have slopeBound : k ≤ slope A s.D (room 10 s.D g) * (1 + f) :=
    selector_width _ _ _ _ _ _ hT (Nat.card_eq_fintype_card.trans_le hF₁)
  obtain ⟨t, hb⟩ := sc.divides
  have ha : d * b = chunks 10 s.D * (t * b) := by rw [hb, mul_assoc]
  obtain ⟨U, hcap, hm⟩ := P.setupPrinter B sc hK hF (k := k) (f := f) ha hb hd hz
  have hc : s.C * s.D * T ≤ (s.b * z) * U.cap := by
    rw [hcap, cap, mul_left_comm (s.b * z)]
    exact Nat.mul_le_mul_left _ hT'
  have bounds := P.limits B U hd (le_refl M) hcap slopeBound
  let names := P.sphereCalls B sc hK hF U
  have priced := hE F B.target U.template U.childBits (P.motionWidth B p l k) f P.height (wd x + wd y)
    (U.family (S := B.target)) q bounds.parent bounds.degree bounds.contacts bounds.span bounds.labels
  have exec := P.executePriced B trials sc hK hF U q ha hb hm hC.symm hLive hUnits hc hDepth
    hi hk bounds priced (le_max_right ..) hJ hw
  refine ⟨U.template, names, rfl, Nat.le_add_right B.target.m U.childBits, ?_, rfl, ?_, bounds.span.trans hJ, ?_, ?_, exec⟩
  · exact Nat.add_le_add_left ((Nat.lt_two_pow_self.le.trans bounds.contacts).trans hJ) _
  · exact (Nat.lt_two_pow_self.le.trans bounds.degree).trans hJ
  · rw [add_comm B.target.ℓ 1]
    exact ((Nat.le_add_right ..).trans bounds.labels).trans (Nat.mul_le_mul_right _ hJ)
  · have ht := card_capacity (Input.design B.target g 10 s.D b d p l).waves (2 ^ B.target.d)
    exact ((P.card_sphereCalls B sc hK hF U).trans (ht.trans bounds.common)).trans hJ

end Unification.OmegaNetworks.Compression.Rounds.SphereScale
end
