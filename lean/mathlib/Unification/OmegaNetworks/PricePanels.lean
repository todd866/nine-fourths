-- SPDX-License-Identifier: Apache-2.0
-- Adapted to the local tensor and price definitions.
import Unification.OmegaNetworks.PriceAccess
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Order.Interval.Finset.Fin

open Unification.OmegaNetworks.Compression.Rounds

/-!
# Addressing the local metadata

One can use the entire bounded-radius input view as the next
dictionary address. This pays a constant factor per wave, avoiding
any need to encode station functions themselves.
-/

noncomputable section
namespace Unification.OmegaNetworks.Compression.Sphere.Surface.Local
open Assembly Coloring
open scoped Classical

namespace Design
variable (a : Design) {F N A : Type} {e k : ℕ}

abbrev selectors (k : ℕ) := Format.vec a.m (.vec a.h (.addr k))
abbrev observed (e k : ℕ) := Fmt.wave a.d a.U (a.U + 1) (.addr e) (.addr k)
abbrev nextWidth (e k : ℕ) := (a.observed e k).width

theorem nextWidth_eq (e k : ℕ) :
    a.nextWidth e k = 2 ^ ((a.d + 1) * (a.U + 1)) * (2 ^ ((a.d + 1) * a.U) * (e + k)) := by
  simp only [nextWidth, observed, Fmt.wave, Fmt.view, Format.width_vec, Format.width_pair, Format.width_addr]

def number (S : Format) : S.obj ≃ B S.width :=
  S.code.trans (Fintype.equivOfCardEq (by simp [Format.width]))

variable [Field F] [Fintype F] [ExpChar F a.p]
variable (hF : a.M * (2 * a.D + 1) < Fintype.card F) (j : Fin a.waves) (menu : a.Menu F N A e)

def nextMenu (k : ℕ) : a.Menu F N A (a.nextWidth e k) := fun v =>
  let w := (number (a.observed e k)).symm v
  ((menu (w 0 0).1).1, route a.p a.l hF j a.g a.H (fun i u => (menu (w i u).1).2)
    (fun i => (w i 0).2.val))

def tariff (k : ℕ) (w : (a.observed e k).obj) :=
  charge a.p a.l hF j a.g a.H (fun i => (menu (w 0 i).1).2) (w 0 0).2.val

def around (v : (a.port e).obj) (z : (a.selectors k).obj) :=
  Fmt.around a.U (a.U + 1) (show (Fmt.waveIn a.m a.d a.h (.addr e) (.addr k)).obj from (v, z))

def update (v : (a.port e).obj) (z : (a.selectors k).obj) :=
  Fmt.update (D := .addr (a.nextWidth e k)) (number (a.observed e k)) (a.around v z)

end Design
namespace Scenario
variable {F N A : Type} [Field F] {a : Design} {e k i : ℕ} {x y : Wire}
    {menu : a.Menu F N A e} (w : Scenario F N A a x y)

theorem Code.around (s : w.Code i menu) (tape : (a.selectors k).obj) (v : B a.m × B a.h)
    (j : B ((a.d + 1) * (a.U + 1))) (l : B ((a.d + 1) * a.U)) :
    let u := w.atlas.around a.U (w.atlas.around (a.U + 1) v j) l
    ((a.around s.tape tape) v.1).2 v.2 j l = ((s.tape u.1).2 u.2, tape u.1 u.2) := by
  unfold Design.around Fmt.around Fmt.expand Fmt.zip Atlas.around
  simp only [s.host]

end Scenario
end Unification.OmegaNetworks.Compression.Sphere.Surface.Local
end

/-! # The deterministic address update implements the semantic expansion -/

noncomputable section
namespace Unification.OmegaNetworks.Compression.Sphere.Surface.Local.Scenario
open Assembly Coloring Transcript
open scoped Classical

variable {F A N : Type} [Field F] [Fintype F] {a : Design} [ExpChar F a.p]
  {e k : ℕ} {x y : Wire} {menu : a.Menu F N A e}
  (w : Scenario F N A a x y) (hF : a.M * (2 * a.D + 1) < Fintype.card F)
  (j : Fin a.waves) (s : w.Code j.val menu)

abbrev actions := Frame.commands w.c a.p a.l hF j s.frame

abbrev Branch := Wave.Index (actions w hF j s)

def scalar (i : Branch w hF j s) := ∏ v, (actions w hF j s v).action.weight (i v)

variable (hk : Frame.budget F a.chart a.g a.H a.M a.D a.U ≤ 2 ^ k)

def selector : Selector (Branch w hF j s) (a.selectors k).obj :=
  (Frame.code w.c a.p a.l hF j s.frame hk).relabel (Equiv.curry _ _ _)

local notation "C" => selector w hF j s hk
local notation "Rec" => w.π.records w.c w.pos s.frame.record (Frame.info w.size s.frame)

theorem weighted (tape : (a.selectors k).obj) :
    Fmt.weight (a.tariff hF j menu k) (a.around s.tape tape) =
      ((C).read tape).elim 0 (scalar w hF j s) := by
  have h := Frame.charge_prod w.c a.p a.l hF j s.frame w.size hk (Function.uncurry tape)
  change _ = ((C).read tape).elim 0 (scalar w hF j s) at h
  rw [← h, Fintype.prod_prod_type]
  refine Finset.prod_congr rfl fun v _ => Finset.prod_congr rfl fun u _ => ?_
  have ha := s.around w tape (v, u)
  unfold Design.tariff
  simp only [ha, Atlas.around_zero, s.read, stored]
  rfl

private theorem read_next (i : Branch w hF j s) (v : B a.m × B a.h) :
    a.nextMenu hF j menu k (((a.update s.tape ((C).write i)) v.1).2 v.2) =
      (w.header v, w.π.records w.c w.pos (Wave.update (actions w hF j s) s.frame.record i)
        (Wave.carryInfo (actions w hF j s) i (Frame.info w.size s.frame)) v) := by
  have hr := Frame.routed a.p a.l hF j w.c s.frame w.size hk i v
  have ha := s.around w ((C).write i) v
  simp only [Design.nextMenu, Design.update, Fmt.update, Equiv.symm_apply_apply, ha,
    Atlas.around_zero, s.read, stored]
  exact congrArg (w.header v, ·) hr

/-- The update and its weights use only the common menu and the
physical tapes, independently of the world realizing the tapes. -/
theorem step :
    ∃ q : Branch w hF j s → w.Code (j.val + 1) (a.nextMenu hF j menu k),
      (∀ i, (q i).tape = a.update s.tape ((C).write i)) ∧
      ∀ u v, w.eval s.frame u v = ∑ i, scalar w hF j s i * w.eval (q i).frame u v := by
  obtain ⟨keys, ext, hkeys⟩ := w.controls
  obtain ⟨q, hq, hinfo, he⟩ := Frame.advance w.c a.p a.l hF j s.frame hkeys w.room
  let out (i : Branch w hF j s) : w.Code (j.val + 1) (a.nextMenu hF j menu k) :=
    { frame := q i
      tape := a.update s.tape ((C).write i)
      host := s.host
      read := by
        intro v
        rw [stored, hq, hinfo]
        exact read_next w hF j s hk i v }
  refine ⟨out, fun _ => rfl, fun u v => ?_⟩
  have h : s.frame.stage.value a.chart = ∑ i, scalar w hF j s i • (q i).stage.value a.chart := by
    funext x
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    exact he x
  unfold eval
  simp only [h, map_sum, map_smul, smul_eq_mul]
  rfl

end Unification.OmegaNetworks.Compression.Sphere.Surface.Local.Scenario
end

/-! # The physical control kernel for one wave -/

noncomputable section
namespace Unification.OmegaNetworks.Compression.Sphere.Surface.Local

open Assembly Coloring
open scoped Classical
universe w
variable {F N A : Type} [Field F] [Fintype F] {a : Design} [ExpChar F a.p]
  {I : Type w} {e k u v n v' n' : ℕ} {x y : Wire} {L : Set (Table F)}

namespace Design
variable (a : Design) [ExpChar F a.p] (hF : a.M * (2 * a.D + 1) < Fintype.card F)
  (j : Fin a.waves) (menu : a.Menu F N A e) (k : ℕ)

/-- One dictionary call for the product of local scalar weights and
the new metadata addresses. -/
def table := weightTable (D := .addr (a.nextWidth e k))
  (number (a.observed e k)) (a.tariff hF j menu k)

def cost (e k v n v' n' : ℕ) (Z : Format) :=
  waveCost a.m a.d a.h a.U (a.U + 1) v n v' n' (.addr e) (.addr k) (.addr (a.nextWidth e k)) +
    4 * (a.selectors k).width + 4 * Z.width

end Design

variable (family : I → Scenario F N A a x y) (Z : Format) (payload : I → Val x → Val y → Z.obj)
  (hF : a.M * (2 * a.D + 1) < Fintype.card F) (j : Fin a.waves) (menu : a.Menu F N A e)

theorem one_wave (hk : Frame.budget F a.chart a.g a.H a.M a.D a.U ≤ 2 ^ k)
    (unique : ∀ s i j, (family s).atlas.graph i j ≠ i →
      ∃! l, (family s).atlas.graph ((family s).atlas.graph i j) l = i)
    (hu : 3 ≤ u) (hU : 0 < a.U)
    (h₁ : Access F u L (a.m + (a.d + 1) * a.U) v n)
    (h₂ : Access F u L (a.m + (a.d + 1) * (a.U + 1)) v' n')
    (hv : 2 ^ a.h * (e + k) ≤ v) (hv' : 2 ^ a.h * (2 ^ ((a.d + 1) * a.U) * (e + k)) ≤ v')
    (hw : 2 * a.nextWidth e k ≤ u) (ht : a.table hF j menu k ∈ L) :
    Transforms F u L (snapshot family Z payload j.val menu)
      (snapshot family Z payload (j.val + 1) (a.nextMenu hF j menu k)) (a.cost e k v n v' n' Z) := by
  let X := snapshot family Z payload j.val menu
  let data (z : X.state × (a.selectors k).obj) :
      (Fmt.waveIn a.m a.d a.h (.addr e) (.addr k)).obj := (z.1.2.tape, z.2)
  have hs := computes_wave (D := .addr (a.nextWidth e k)) hu hU (Nat.succ_pos _) h₁ h₂
    (by simpa using hv) (by simpa [Fmt.view] using hv') (Design.number (a.observed e k))
    (a.tariff hF j menu k) (by simpa only [Format.width_addr, two_mul] using hw) ht data (by
      intro z
      change ∀ i j, _ → _
      simp only [data, z.1.2.host]
      exact unique z.1.1)
  obtain ⟨fn, hfn, he⟩ := hs
  let _ := Fintype.ofFinite (a.selectors k).obj
  have kernels := (Kernel.sum_hidden hu hfn).par (Map.circuit hu (Circuit.id F Z))
  refine ⟨_, kernels, ?_⟩
  rintro ⟨i, s⟩
  let w := family i
  let sel := w.selector hF j s hk
  obtain ⟨q, hq, hv⟩ := w.step hF j s hk
  refine ⟨w.Branch hF j s, inferInstance, fun z => ⟨i, q z⟩, w.scalar hF j s, hv, ?_⟩
  rintro a' b' ⟨v, z⟩
  have term (c : (a.selectors k).obj) : fn (s.tape, c) v =
      (sel.read c).elim 0 (fun k => if (q k).tape = v then w.scalar hF j s k else 0) := by
    have eq := he (⟨i, s⟩, c) v
    change fn (s.tape, c) v = @ite F (a.update s.tape c = v) (Classical.propDecidable _)
      (Fmt.weight (a.tariff hF j menu k) (a.around s.tape c)) 0 at eq
    rw [w.weighted hF j s hk] at eq
    change fn (s.tape, c) v = @ite F (a.update s.tape c = v) (Classical.propDecidable _)
      ((sel.read c).elim 0 _) 0 at eq
    cases h : sel.read c with
    | none => simpa only [h, Option.elim_none, ite_self] using eq
    | some k =>
      have hk := (sel.valid _ _).mp h
      simp only [h, Option.elim_some] at eq
      simp only [Option.elim_some]
      have et : (q k).tape = a.update s.tape c := by rw [hk]; exact hq k
      rw [et]
      by_cases he : a.update s.tape c = v <;> simpa [he] using eq
  change (∑ c, fn (s.tape, c) v) * (if payload i a' b' = z then 1 else 0) =
    ∑ k, @ite F (((q k).tape, payload i a' b') = (v, z))
      (Classical.propDecidable _) (w.scalar hF j s k) 0
  simp only [term, Transcript.Selector.sum, Finset.sum_mul, Prod.mk.injEq]
  by_cases h : payload i a' b' = z <;> simp [h]

end Unification.OmegaNetworks.Compression.Sphere.Surface.Local
end

/-!
# Composition across all waves

The number of calls, the address-width inflation, and the dictionary
are independent of the number of hosts and blocks in the family.
-/

noncomputable section
namespace Unification.OmegaNetworks.Compression.Sphere.Surface.Local
open Assembly Coloring
open scoped Classical

namespace Design
variable (a : Design) {F N A : Type} {e k : ℕ}

def widthAt (e k : ℕ) : ℕ → ℕ
  | 0 => e
  | i + 1 => a.nextWidth (widthAt e k i) k

def factor := 2 ^ ((a.d + 1) * (a.U + 1)) * 2 ^ ((a.d + 1) * a.U) + 1

theorem width_bound (e k i : ℕ) : a.widthAt e k i + k ≤ a.factor ^ i * (e + k) := by
  induction i with
  | zero => simp [widthAt]
  | succ i ih =>
    rw [widthAt, nextWidth_eq, pow_succ', mul_assoc]
    refine le_trans ?_ (Nat.mul_le_mul_left a.factor ih)
    conv_rhs => rw [factor, add_mul, one_mul, mul_assoc]
    omega

def maxWidth (e k : ℕ) := a.factor ^ a.waves * (e + k)

theorem fits_width {i : ℕ} (h : i ≤ a.waves) : a.widthAt e k i + k ≤ a.maxWidth e k :=
  (a.width_bound _ _ _).trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by unfold factor; omega) h))

def totalCost (e k v n v' n' : ℕ) (Z : Format) :=
  4 * ((a.port e).pair Z).width + ∑ i ∈ Finset.range a.waves, a.cost (a.widthAt e k i) k v n v' n' Z

variable [Field F] [Fintype F] [ExpChar F a.p] (hF : a.M * (2 * a.D + 1) < Fintype.card F)
  (menu : a.Menu F N A e) (k : ℕ)

def menuAt : (i : ℕ) → i ≤ a.waves → a.Menu F N A (a.widthAt e k i)
  | 0, _ => menu
  | i + 1, h => a.nextMenu hF ⟨i, h⟩ (menuAt i (Nat.le_of_succ_le h)) k

def calls := Finset.univ.image (fun j : Fin a.waves => a.table hF j (a.menuAt hF menu k j.val j.isLt.le) k)

theorem card_calls : (a.calls hF menu k).card ≤ a.waves := by
  exact Finset.card_image_le.trans_eq (Fintype.card_fin _)

end Design

universe w
variable {F N A : Type} [Field F] [Fintype F] {a : Design} [ExpChar F a.p]
  {I : Type w} {e k u v n v' n' : ℕ} {x y : Wire} {L : Set (Table F)}
  (family : I → Scenario F N A a x y) (Z : Format) (payload : I → Val x → Val y → Z.obj)
  (hF : a.M * (2 * a.D + 1) < Fintype.card F) (menu : a.Menu F N A e)

theorem all_waves (hk : Frame.budget F a.chart a.g a.H a.M a.D a.U ≤ 2 ^ k)
    (unique : ∀ s i j, (family s).atlas.graph i j ≠ i →
      ∃! l, (family s).atlas.graph ((family s).atlas.graph i j) l = i)
    (hu : 3 ≤ u) (hU : 0 < a.U)
    (h₁ : Access F u L (a.m + (a.d + 1) * a.U) v n)
    (h₂ : Access F u L (a.m + (a.d + 1) * (a.U + 1)) v' n')
    (hv : 2 ^ a.h * a.maxWidth e k ≤ v)
    (hv' : 2 ^ a.h * (2 ^ ((a.d + 1) * a.U) * a.maxWidth e k) ≤ v')
    (hw : 2 * a.maxWidth e k ≤ u) (ht : ↑(a.calls hF menu k) ⊆ L) :
    Transforms F u L (snapshot family Z payload 0 menu)
      (snapshot family Z payload a.waves (a.menuAt hF menu k a.waves le_rfl))
      (a.totalCost e k v n v' n' Z) := by
  suffices ∀ i (hi : i ≤ a.waves),
      Transforms F u L (snapshot family Z payload 0 menu)
        (snapshot family Z payload i (a.menuAt hF menu k i hi))
        (4 * ((a.port e).pair Z).width + ∑ j ∈ Finset.range i, a.cost (a.widthAt e k j) k v n v' n' Z)
      from this _ le_rfl
  intro i
  induction i with
  | zero =>
    intro _
    simp only [Finset.range_zero, Finset.sum_empty, add_zero]
    exact Transforms.refl hu _
  | succ i ih =>
    intro hi
    have he := a.fits_width (e := e) (k := k) (Nat.le_of_succ_le hi)
    have hn : a.nextWidth (a.widthAt e k i) k ≤ a.maxWidth e k :=
      (Nat.le_add_right (a.widthAt e k (i + 1)) k).trans (a.fits_width hi)
    have call := ht (Finset.mem_image_of_mem _ (Finset.mem_univ (⟨i, hi⟩ : Fin a.waves)))
    rw [Finset.sum_range_succ, ← add_assoc]
    exact (ih (Nat.le_of_succ_le hi)).comp (one_wave family Z payload hF ⟨i, hi⟩ _ hk unique hu hU h₁ h₂
      ((Nat.mul_le_mul_left _ he).trans hv)
      ((Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ he)).trans hv')
      ((Nat.mul_le_mul_left _ hn).trans hw) call)

end Unification.OmegaNetworks.Compression.Sphere.Surface.Local
end

/-!
# The two costs of reading a bounded neighborhood

Only work done once per host pays for global addresses. Work repeated
in each of its blocks depends on the short labels and on the price
per bit, independently of the threshold of the permutation theorem.
-/

noncomputable section
namespace Unification.OmegaNetworks.Compression.Sphere.Surface.Local
open Assembly Coloring Rounds.Contraction
open BatchDescent.Phase.Poly (pow_sum)

structure Rates where
  m : ℕ
  h : ℕ
  X : ℕ
  Y : ℕ
  short : 10000 ≤ Y
  long : 1000 + 10 * m + 10 * Y ≤ X

namespace Rates
variable (a : Rates)
theorem incl : a.Y ≤ a.X := by have := a.long; omega
theorem two : 2 ≤ a.Y := by have := a.short; omega
theorem two' : 2 ≤ a.X := a.two.trans a.incl

def bound (b z i : ℕ) := b * a.X ^ i + (b * 2 ^ a.h + z) * a.Y ^ i
abbrev Paid (b z i n : ℕ) := n ≤ a.bound b z i
abbrev Row := a.Paid 1 0
abbrev Host := a.Paid (2 ^ a.m) 0

variable {a} {b z i j n l : ℕ}

theorem Paid.up (h : a.Paid b z i n) (e : i ≤ j) : a.Paid b z j n := by
  refine h.trans (Nat.add_le_add (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right ?_ e))
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right ?_ e)))
  · exact lt_of_lt_of_le (by decide) a.two'
  · exact lt_of_lt_of_le (by decide) a.two

theorem Paid.plus (h : a.Paid b z i n) (e : a.Paid b z j l) :
    a.Paid b z (max i j + 1) (n + l) := by
  refine (Nat.add_le_add h e).trans ?_
  unfold bound
  rw [add_add_add_comm, ←mul_add, ←mul_add]
  exact Nat.add_le_add (Nat.mul_le_mul_left _ (pow_sum a.two' ..)) (Nat.mul_le_mul_left _ (pow_sum a.two ..))

theorem Paid.times (h : a.Paid b z i n) (e : l ≤ a.Y) : a.Paid b z (i + 1) (l * n) := by
  refine (Nat.mul_le_mul e h).trans ?_
  unfold bound
  rw [mul_comm a.Y, add_mul, mul_assoc, mul_assoc, pow_succ, pow_succ]
  exact Nat.add_le_add_right (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ a.incl)) _

theorem Paid.scale (h : a.Paid b z i n) (l : ℕ) (e : l ≤ 10000 := by decide) :
    a.Paid b z (i + 1) (l * n) := h.times (e.trans a.short)

theorem high (h : n ≤ a.X ^ i) : a.Row i n := by
  simpa only [Row, Paid, bound, one_mul, add_zero] using h.trans (Nat.le_add_right _ (2 ^ a.h * a.Y ^ i))

theorem low (h : n ≤ a.Y ^ i) : a.Row i (2 ^ a.h * n) := by
  simpa only [Row, Paid, bound, one_mul, add_zero] using
    (Nat.mul_le_mul_left (2 ^ a.h) h).trans (Nat.le_add_left _ (a.X ^ i))

theorem big (h : n ≤ a.X) : a.Row 1 n := high (by simpa using h)

theorem Row.hosts (h : a.Row i n) : a.Host i (2 ^ a.m * n) := by
  simpa only [Host, Paid, bound, one_mul, add_zero, mul_add, mul_assoc] using Nat.mul_le_mul_left (2 ^ a.m) h

theorem Row.fan (h : a.Row i n) (e : 2 ^ l ≤ a.Y) : a.Host (i + 1) (2 ^ (a.m + l) * n) := by
  simpa only [pow_add, mul_assoc] using Row.hosts (Paid.times h e)

theorem Host.carry (h : a.Host i n) : a.Paid (2 ^ a.m) z i (n + z) := by
  refine (Nat.add_le_add h (Nat.le_mul_of_pos_right z (pow_pos (lt_of_lt_of_le (by decide) a.two) i))).trans_eq ?_
  unfold bound
  rw [add_zero, add_mul, add_assoc]

variable (a) {F : Type} [Field F] (p : Prices F)

theorem fee (s v : ℕ) (hs : 2 ^ s ≤ a.Y) (hW : 1 + p.W ≤ a.Y) (hw : 1 + p.w ^ p.power ≤ a.X)
    (hv : a.Row i v) : a.Host (max i 1 + 4) (p.fee (a.m + s) v) := by
  have h := (((Row.fan (Paid.plus hv (big hw)) hs).times hW).scale 1000)
  unfold Prices.fee
  rw [mul_assoc, mul_assoc, add_assoc v]
  exact h

theorem gather (s v n : ℕ) (hs : 2 ^ s ≤ a.Y) (hv : a.Row 4 v) (hn : a.Host 8 n) :
    a.Host 205 (gatherCost a.m s v n) := by
  have lt := (Nat.lt_two_pow_self (n := s)).le.trans hs
  have hl := a.long
  have h₁ := Row.fan (high (Nat.pow_le_pow_left (show 100 + (a.m + s + 3 * a.m + 1) ≤ a.X by omega) 200)) hs
  have h₂ := Row.fan (Paid.plus (big (show a.m + s + 1 ≤ a.X by omega)) hv) hs
  have e := ((hn.scale 4).plus (h₁.scale 4)).plus (h₂.scale 1100)
  unfold gatherCost
  rw [mul_assoc 1100, add_right_comm (a.m + s) v 1]
  exact e.up (by decide)

theorem rows (d : ℕ) (A : Format) (hd : 2 ^ d ≤ a.Y) (hA : A.width ≤ a.Y ^ 4) :
    a.Host 5 (Fmt.rows a.m d a.h A).width := by
  rw [Fmt.width_rows]
  have hm := big (show a.m ≤ a.X by have := a.long; omega)
  exact Row.hosts ((Paid.times hm hd).plus (low hA))

theorem expand (d r v n : ℕ) (A : Format) (hd : 2 ^ d ≤ a.Y) (hs : 2 ^ ((d + 1) * r) ≤ a.Y)
    (hv : a.Row 4 v) (hn : a.Host 8 n) (hA : A.width ≤ a.Y ^ 4)
    (hB : (Fmt.view d r A).width ≤ a.Y ^ 4) :
    a.Host 206 (expandCost a.m d a.h r v n A) := by
  have ht : 100 + (a.m + 2 ^ ((d + 1) * r)) ≤ a.X := by have := a.long; omega
  have hb := Row.hosts (high (Nat.pow_le_pow_left ht 200))
  have hh := (a.rows d A hd hA).plus (a.rows d _ hd hB)
  exact ((hh.plus hb).scale 200).plus (a.gather _ _ _ hs hv hn)

theorem update (d : ℕ) (A D : Format) (hd : 2 ^ d ≤ a.Y)
    (hw : 1 + A.width + D.width ≤ a.Y ^ 4) : a.Host 5 (updateCost a.m d a.h A D) := by
  have hm := big (show a.m ≤ a.X by have := a.long; omega)
  exact Row.hosts (((Paid.times hm hd).scale 4).plus (low hw))

theorem wave (d r t v n v' n' : ℕ) (A C D : Format)
    (hd : 2 ^ d ≤ a.Y) (hr : 2 ^ ((d + 1) * r) ≤ a.Y) (ht : 2 ^ ((d + 1) * t) ≤ a.Y)
    (hv : a.Row 4 v) (hn : a.Host 8 n) (hv' : a.Row 4 v') (hn' : a.Host 8 n')
    (hw : 1 + (Fmt.wave d r t A C).width + D.width ≤ a.Y ^ 4) :
    a.Host 209 (waveCost a.m d a.h r t v n v' n' A C D) := by
  have h₂ : (Fmt.wave d r t A C).width ≤ a.Y ^ 4 := by omega
  have mono (s : ℕ) (B : Format) : B.width ≤ (Fmt.view d s B).width := by
    rw [Fmt.view, Format.width_vec]
    exact Nat.le_mul_of_pos_left _ (by positivity)
  have h₁ := (mono t (Fmt.view d r (A.pair C))).trans h₂
  have h₀ := (mono r (A.pair C)).trans h₁
  have hc := ((a.rows d _ hd h₀).scale 12).plus (a.expand d r _ _ _ hd hr hv hn h₀ h₁)
  exact (hc.plus (a.expand d t _ _ _ hd ht hv' hn' h₁ h₂)).plus (a.update d _ _ hd hw)

end Rates
end Unification.OmegaNetworks.Compression.Sphere.Surface.Local
end

/-! # A uniform price for a complete movement schedule -/

noncomputable section
namespace Unification.OmegaNetworks.Compression.Sphere.Surface.Local

open Assembly Coloring Rounds.Contraction
open scoped Classical
namespace Design
variable (a : Design) {F : Type} [Field F] (p : Prices F) (e k : ℕ)

abbrev hops := (a.d + 1) * (a.U + 1)
def payloadCap := 2 ^ a.h * (2 ^ a.hops * a.maxWidth e k)
def fees (r : ℕ) := p.fee (a.m + r) (a.payloadCap e k)
def price := a.totalCost e k (a.payloadCap e k) (a.fees p e k ((a.d + 1) * a.U))
  (a.payloadCap e k) (a.fees p e k a.hops)

theorem le_hops : (a.d + 1) * a.U ≤ a.hops := Nat.mul_le_mul_left _ (Nat.le_succ _)
theorem degree_le_hops : a.d ≤ a.hops :=
  (Nat.le_succ _).trans (Nat.le_mul_of_pos_right _ (Nat.succ_pos _))

/-- A common pair of budgets may be used for all three parts of
concentration. The exterior register is only carried here. -/
theorem price_bound (Z : Format) (X Y : ℕ) (hs : 10000 ≤ Y) (hl : 1000 + 10 * a.m + 10 * Y ≤ X)
    (hW : 1 + p.W ≤ Y) (hw : 1 + p.w ^ p.power ≤ X) (ht : 2 ^ a.hops ≤ Y)
    (hb : 1 + 2 * a.maxWidth e k ≤ Y) (hN : a.waves ≤ Y) :
    a.price p e k Z ≤ 2 ^ a.m * X ^ 215 + (2 ^ (a.m + a.h) + Z.width) * Y ^ 215 := by
  let c : Rates := ⟨a.m, a.h, X, Y, hs, hl⟩
  let v := a.payloadCap e k
  let j := (a.d + 1) * a.U
  let n := a.fees p e k j
  let n' := a.fees p e k a.hops
  have hd := (Nat.pow_le_pow_right (by decide : 0 < 2) a.degree_le_hops).trans ht
  have hj := (Nat.pow_le_pow_right (by decide : 0 < 2) a.le_hops).trans ht
  have w₀ : e + k ≤ a.maxWidth e k := a.fits_width (Nat.zero_le _)
  have w₁ : Y ≤ Y ^ 4 := Nat.le_self_pow (by decide) _
  have hv : c.Row 4 v := by
    apply Rates.low
    change 2 ^ a.hops * a.maxWidth e k ≤ Y ^ 4
    refine (Nat.mul_le_mul ht (by omega : a.maxWidth e k ≤ Y)).trans ?_
    rw [← pow_two]
    exact Nat.pow_le_pow_right (by omega) (by decide)
  have hn : c.Host 8 n := c.fee p _ _ hj hW hw hv
  have hn' : c.Host 8 n' := c.fee p _ _ ht hW hw hv
  have hz : c.Host 4 (a.selectors k).width := by
    rw [selectors, Format.width_vec, Format.width_vec, Format.width_addr]
    exact Rates.Row.hosts (Rates.low (by change k ≤ Y ^ 4; omega))
  have start : c.Paid (2 ^ a.m) Z.width 6 (4 * ((a.port e).pair Z).width) := by
    rw [Format.width_pair]
    have he := c.rows a.d (.addr e) hd (by rw [Format.width_addr]; change e ≤ Y ^ 4; omega)
    exact (Rates.Host.carry he).scale 4
  have one (i : ℕ) (hi : i ∈ Finset.range a.waves) :
      c.Paid (2 ^ a.m) Z.width 212 (a.cost (a.widthAt e k i) k v n v n' Z) := by
    let q := a.widthAt e k i
    let l := a.nextWidth q k
    have hq : l + k ≤ a.maxWidth e k := a.fits_width (Nat.succ_le_of_lt (Finset.mem_range.mp hi))
    have hr : 1 + (a.observed q k).width + (Format.addr l).width ≤ c.Y ^ 4 := by
      rw [Format.width_addr]
      change 1 + l + l ≤ Y ^ 4
      omega
    have he := c.wave a.d a.U (a.U + 1) v n v n' (.addr q) (.addr k) (.addr l)
      hd hj ht hv hn hv hn' hr
    have h' := Rates.Host.carry (z := Z.width) (he.plus (hz.scale 4))
    refine le_trans ?_ ((h'.scale 4).up (by decide))
    unfold cost
    change _ + 4 * Z.width ≤ 4 * (_ + Z.width)
    rw [mul_add]
    exact Nat.add_le_add_right (Nat.le_mul_of_pos_left _ (by decide)) _
  have sum := Finset.sum_le_sum one
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at sum
  have hh : c.Paid (2 ^ a.m) Z.width 213
      (∑ i ∈ Finset.range a.waves, a.cost (a.widthAt e k i) k v n v n' Z) :=
    sum.trans (Rates.Paid.times (show c.Paid _ _ _ _ from le_rfl) hN)
  rw [pow_add]
  exact (start.plus hh).up (by decide)

end Design

universe w
variable {F N A : Type} [Field F] [Fintype F] {a : Design} [ExpChar F a.p]
  {I : Type w} {e k u : ℕ} {x y : Wire} {L : Set (Table F)}
  (family : I → Scenario F N A a x y) (Z : Format) (payload : I → Val x → Val y → Z.obj)
  (hF : a.M * (2 * a.D + 1) < Fintype.card F) (menu : a.Menu F N A e) (p : Prices F)

theorem priced_waves (hk : Frame.budget F a.chart a.g a.H a.M a.D a.U ≤ 2 ^ k)
    (unique : ∀ s i j, (family s).atlas.graph i j ≠ i →
      ∃! l, (family s).atlas.graph ((family s).atlas.graph i j) l = i)
    (hu : 3 ≤ u) (hU : 0 < a.U) (hw : a.m + a.hops ≤ p.w)
    (hb : 2 * a.maxWidth e k ≤ u) (ht : ↑(a.calls hF menu k) ⊆ L) :
    Transforms F u L (snapshot family Z payload 0 menu)
      (snapshot family Z payload a.waves (a.menuAt hF menu k a.waves le_rfl))
      (a.price p e k Z) := by
  have h₀ : 0 < a.m + (a.d + 1) * a.U := by positivity
  have h₁ := Nat.add_le_add_left a.le_hops a.m
  refine all_waves family Z payload hF menu hk unique hu hU
    (p.access hu h₀ (h₁.trans hw) _) (p.access hu (h₀.trans_le h₁) hw _) ?_ ?_ hb ht
  · exact Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_left _ (by positivity))
  · exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) a.le_hops))

end Unification.OmegaNetworks.Compression.Sphere.Surface.Local
end

/-! # Short records for initial concentration -/

noncomputable section
namespace Unification.OmegaNetworks.Compression.Assembly.Boot
open Coloring Neighborhood

abbrev own (d r s e k : ℕ) := Format.pair (.addr e)
  (.pair (.addr ((d + 1) * r + 1)) (.pair (.addr ((d + 1) * s + 1)) (.addr k)))
abbrev query (d r s e k : ℕ) := (own d r s e k).pair (.vec d (own d r s e k))
abbrev selectors (m h k : ℕ) := Format.vec m (.vec h (.addr k))
abbrev source (m d h e k : ℕ) := (Fmt.rows m d h (.addr e)).pair (selectors m h k)

def cost (m d h r s e k v n : ℕ) (Z : Format) :=
  paintCost m d r + paintCost m d s + gatherCost m d v n +
    500 * (Fmt.rows m d h (query d r s e k)).width + 4 * Z.width

variable {m d h e k : ℕ} (r s : ℕ)

def colored (z : (source m d h e k).obj) : (Fmt.rows m d h (own d r s e k)).obj :=
  let g i := (z.1 i).1
  fun i => (g i, fun j => ((z.1 i).2 j, tone g r i, tone g s i, z.2 i j))

def around (z : (source m d h e k).obj) : (Fmt.rows m d h (query d r s e k)).obj :=
  let b := colored r s z
  fun i => ((b i).1, fun j => ((b i).2 j, fun l => (b ((b i).1 l)).2 j))

end Unification.OmegaNetworks.Compression.Assembly.Boot
end

/-! # The initial dictionary and its single validity test -/

noncomputable section
namespace Unification.OmegaNetworks.Compression.Rounds.Input
open Assembly Coloring Routing.Private Sphere.Surface.Local SphereScale
open scoped Classical

variable {F K : Type} [Field F] [Field K] [Algebra K F] {g ℓ D T b d p l : ℕ}
    (S : Scheme F)

local notation "Cfg" => design S g ℓ D b d p l
local notation "R" => 2 * D ^ 5 + 2
local notation "Q" => horizon (D ^ 5) (Design.waves Cfg) 0

abbrev panelQuery (g ℓ D b d p l k : ℕ) :=
  Boot.query S.d (2 * D ^ 5 + 2) (horizon (D ^ 5) (design S g ℓ D b d p l).waves 0) S.ℓ k

local notation "Query" => panelQuery S g ℓ D b d p l

def panelMenu (hK : Ready K ℓ D g (p ^ l) b d) (k : ℕ) :
    (Cfg).Menu F (B S.k) (B S.ℓ) (Query k).width := fun j =>
  let v := (Design.number (Query k)).symm j
  if live S v.1.1 then
    if h : v.1.2.2.2.val < Fintype.card (Shape (probes ℓ D) b d) then
      viewStart S hK v.1.1 v.1.2.1 v.1.2.2.1 (fun i => (v.2 i).1) (fun i => (v.2 i).2.1)
        (fun j => decide (j ≠ 0)) ((Fintype.equivFin _).symm ⟨_, h⟩)
    else (v.1.1, none)
  else (v.1.1, none)

def panelGuard (_sc : Scales g ℓ D T (p ^ l) b d) (k : ℕ) (v : (Query k).obj) : F :=
  if live S v.1.1 then
    if v.1.2.2.2.val < Fintype.card (Shape (probes ℓ D) b d) then 1 else 0
  else if v.1.2.2.2 = 0 then 1 else 0

def panelTable (sc : Scales g ℓ D T (p ^ l) b d) (k : ℕ) : Table F :=
  weightTable (D := .addr (Query k).width) (Design.number (Query k)) (panelGuard S sc k)

def panelAround (_sc : Scales g ℓ D T (p ^ l) b d) {k : ℕ} (z : S.format.obj)
    (c : (Boot.selectors S.m S.h k).obj) : (Fmt.rows S.m S.d S.h (Query k)).obj :=
  Boot.around R Q (z, c)

def panelTape (sc : Scales g ℓ D T (p ^ l) b d) {k : ℕ} (z : S.format.obj)
    (c : (Boot.selectors S.m S.h k).obj) :=
  Fmt.update (D := .addr (Query k).width) (Design.number (Query k)) (panelAround S sc z c)

end Unification.OmegaNetworks.Compression.Rounds.Input
end

/-! # Choosing an initial shape once at each occupied occurrence -/

noncomputable section
namespace Unification.OmegaNetworks.Compression.Rounds.Input
open Assembly Coloring Routing.Private Sphere.Surface.Local SphereScale Transcript Finset
open scoped Classical

variable {F K : Type} [Field F] [Field K] [Algebra K F] {x y : Wire}
  {h g ℓ D T b d p l k : ℕ} {W : ℝ}
  (P : Input F x y h D T (d * b) g W) {S : Scheme F} {z : S.format.obj}
  (A : P.HostChart S z)

local notation "Sh" => Shape (probes ℓ D) b d

private theorem fits (hk : initialChoices ℓ D b d ≤ 2 ^ k) : Fintype.card Sh ≤ 2 ^ k := by
  rw [card_shape]
  exact hk

def panelSelector (hk : initialChoices ℓ D b d ≤ 2 ^ k) :
    Selector (P.Occupied → Sh) (Boot.selectors S.m S.h k).obj :=
  (Selector.scattered A.coord (fun _ => Sh) (fun _ => fits hk)).relabel (Equiv.curry _ _ _)

omit [Field F] in
theorem panelSelector_at (hk : initialChoices ℓ D b d ≤ 2 ^ k) (s : P.Occupied → Sh) (v : P.Occupied) :
    (((P.panelSelector A hk).write s) (A.coord v).1 (A.coord v).2).val =
      (Fintype.equivFin Sh (s v)).val :=
  Selector.scatter_at A.coord (fun _ => Sh) (fun _ => fits hk) s v

variable (sc : Scales g ℓ D T (p ^ l) b d) (hK : Ready K ℓ D g (p ^ l) b d)
  (s : P.Occupied → Shape (probes ℓ D) b d) {t : S.Presentation z P.diagram}
  (H : P.Placed t A.coord (fun i => (A.tone (2 * D ^ 5 + 2) i).val) (fun v => decide (v.2.2 ≠ 0)))
include H

theorem panelWeight (hk : initialChoices ℓ D b d ≤ 2 ^ k) (c : (Boot.selectors S.m S.h k).obj) :
    Fmt.weight (panelGuard S sc k) (panelAround S sc z c) =
      ((P.panelSelector A hk).read c).elim 0 (fun _ => 1) := by
  let w (v : B S.m × B S.h) := panelGuard S sc k (((panelAround S sc z c) v.1).2 v.2)
  have hw := Selector.scattered_weight A.coord (fun _ => Sh) (fun _ => fits hk)
    (Function.uncurry c) (fun _ _ => (1 : F)) w (by
      intro j
      have hj := (H.live_iff (A.coord j)).mpr ⟨j, rfl⟩
      simp only [w, panelGuard, panelAround, Boot.around, Boot.colored, hj, ite_true, Function.uncurry]
      split_ifs <;> rfl)
    (by
      intro v hv
      have hv' := mt (H.live_iff v).mp hv
      simp only [w, panelGuard, panelAround, Boot.around, Boot.colored, hv', ite_false, Function.uncurry]
      split_ifs <;> rfl)
  simp only [prod_const_one, Fintype.prod_prod_type] at hw
  exact hw

/-- The physical tape and the initial frame agree at every host, including vacant slots. -/
def panelCode (hr : P.LocalRanks) (hk : initialChoices ℓ D b d ≤ 2 ^ k) :
    (P.localWorld A sc hK s).Code 0 (panelMenu S hK k) where
  frame := P.start A sc hK s
  tape := panelTape S sc z ((P.panelSelector A hk).write s)
  host _ := rfl
  read := by
    intro i
    simp only [panelTape, Fmt.update, panelMenu, Equiv.symm_apply_apply, panelAround, Boot.around, Boot.colored]
    by_cases hi : i ∈ Set.range A.coord
    · obtain ⟨j, rfl⟩ := hi
      have hj := (H.live_iff (A.coord j)).mpr ⟨j, rfl⟩
      simp only [hj, ite_true, P.panelSelector_at, Fin.is_lt, ↓reduceDIte, Fin.eta, Equiv.symm_apply_apply]
      exact (P.start_at A sc hK s H hr j).symm
    · rw [ite_eq_right (mt (H.live_iff i).mp hi)]
      exact (P.start_away A sc hK s i hi).symm

end Unification.OmegaNetworks.Compression.Rounds.Input
end

/-! # Pricing the two colorings and the initial shape lookup -/

noncomputable section
namespace Unification.OmegaNetworks.Compression.Sphere.Surface.Local
open Assembly Coloring Rounds.Contraction

namespace Rates
variable (a : Rates)

def paintSize (d r : ℕ) :=
  let q := (d + 1) * r
  2 ^ ((Neighborhood.Check q).width + q + 1)

theorem paint (d r : ℕ) (hs : paintSize d r ≤ a.Y) :
    a.Host 213 (Neighborhood.paintCost a.m d r) := by
  let q := (d + 1) * r
  have ht : 2 ^ q ≤ a.Y :=
    (Nat.pow_le_pow_right (by decide) (by omega : q ≤ (Neighborhood.Check q).width + q + 1)).trans hs
  have hl := a.long
  have hx : 100 + (a.m + 2 ^ q) ≤ a.X := by omega
  have h₁ := Row.hosts (high (Nat.pow_le_pow_left hx 210))
  have h₂ := Row.hosts (Paid.scale (big (hs.trans a.incl)) 32)
  have h₃ : a.Host 1 (Neighborhood.Colors a.m q).width := by
    rw [Neighborhood.Colors, Format.width_vec, Format.width_addr]
    exact Row.hosts (big ((Nat.lt_two_pow_self (n := q)).trans_le (ht.trans a.incl)))
  exact ((h₁.scale 4).plus h₂).plus (h₃.scale 4)

end Rates

namespace Design
variable (a : Design) {F : Type} [Field F] (p : Prices F)

abbrev radius := 2 * a.U + 2
abbrev range := horizon a.U a.waves 0
abbrev own (e k : ℕ) := Boot.own a.d a.radius a.range e k
abbrev entryWidth (e k : ℕ) := (Boot.query a.d a.radius a.range e k).width
def entryCap (e k : ℕ) := 2 ^ a.h * (a.own e k).width
def entryCost (e k : ℕ) := Boot.cost a.m a.d a.h a.radius a.range e k
  (a.entryCap e k) (p.fee (a.m + a.d) (a.entryCap e k))

def coloringSize := Rates.paintSize a.d a.radius + Rates.paintSize a.d a.range

theorem entry_bound (e k : ℕ) (Z : Format) (X Y : ℕ)
    (hs : 10000 ≤ Y) (hl : 1000 + 10 * a.m + 10 * Y ≤ X)
    (hW : 1 + p.W ≤ Y) (hw : 1 + p.w ^ p.power ≤ X) (ht : 2 ^ a.d ≤ Y)
    (hb : a.entryWidth e k ≤ Y) (hc : a.coloringSize ≤ Y) :
    a.entryCost p e k Z ≤ 2 ^ a.m * X ^ 217 + (2 ^ (a.m + a.h) + Z.width) * Y ^ 217 := by
  let c : Rates := ⟨a.m, a.h, X, Y, hs, hl⟩
  let v := a.entryCap e k
  have he : a.entryWidth e k ≤ c.Y ^ 4 := hb.trans (Nat.le_self_pow (by decide) _)
  have hv : c.Row 4 v := by
    apply Rates.low
    refine le_trans ?_ he
    conv_rhs => rw [entryWidth, Boot.query, Format.width_pair]
    exact Nat.le_add_right ..
  have hf := c.fee p a.d v ht hW hw hv
  have hg := c.gather a.d v _ ht hv hf
  have hr := c.paint a.d a.radius ((Nat.le_add_right ..).trans hc)
  have hu := c.paint a.d a.range ((Nat.le_add_left ..).trans hc)
  have hrow := (c.rows a.d _ ht he).scale 500
  have h := Rates.Host.carry (z := Z.width) (((hr.plus hu).plus hg).plus hrow)
  rw [pow_add]
  refine le_trans ?_ (h.scale 4)
  unfold entryCost Boot.cost
  change _ + 4 * Z.width ≤ 4 * (_ + Z.width)
  rw [mul_add]
  exact Nat.add_le_add_right (Nat.le_mul_of_pos_left _ (by decide)) _

end Design
end Unification.OmegaNetworks.Compression.Sphere.Surface.Local
end

/-!
# Concentration up to the final split

The pass-through register has an exact linear charge independent
of the old label width. The latter can grow when rounds repeat.
-/

noncomputable section
namespace Unification.OmegaNetworks.Compression.Sphere.Surface.Local.Design
open Assembly Coloring Rounds.Contraction
variable (a : Design) {F : Type} [Field F] (p : Prices F) (e k : ℕ)

abbrev lastWidth := a.widthAt (a.entryWidth e k) k a.waves

def arity := 3 + 2 * a.maxWidth (a.entryWidth e k) k

theorem entry_fits : 2 * a.entryWidth e k ≤ a.arity e k := by
  have h : a.entryWidth e k + k ≤ a.maxWidth (a.entryWidth e k) k := a.fits_width (Nat.zero_le _)
  unfold arity
  omega

theorem last_fits : a.lastWidth e k ≤ a.arity e k := by
  have h : a.lastWidth e k + k ≤ a.maxWidth (a.entryWidth e k) k := a.fits_width le_rfl
  unfold arity
  omega

/-- This multiplier depends only on the local geometric bounds. -/
def inflation := 10000 + a.coloringSize + 2 ^ a.hops + a.waves+
  2 * a.factor ^ a.waves * ((1 + 2 ^ a.d) * ((a.d + 1) * a.radius + (a.d + 1) * a.range + 2) + 1)

theorem arity_bound : a.arity e k ≤ a.inflation * (1 + e + k) := by
  have h₀ : a.entryWidth e k =
      (1 + 2 ^ a.d) * (e + (a.d + 1) * a.radius + (a.d + 1) * a.range + 2 + k) := by
    simp only [entryWidth, Boot.query, Boot.own, Format.width_pair, Format.width_vec, Format.width_addr]
    rw [Format.width_addr, Format.width_addr]
    ring
  have est (b c f x : ℕ) : 3 + 2 * (f * (b * (e + c + 2 + k) + k)) ≤
      (10000 + x + 2 * f * (b * (c + 2) + 1)) * (1 + e + k) := by ring_nf; omega
  unfold arity maxWidth inflation
  rw [h₀]
  simpa only [add_assoc] using est (1 + 2 ^ a.d) ((a.d + 1) * a.radius + (a.d + 1) * a.range)
    (a.factor ^ a.waves) (a.coloringSize + 2 ^ a.hops + a.waves)

def work (Z : Format) := a.entryCost p e k Z + a.price p (a.entryWidth e k) k Z

theorem work_split (Z : Format) :
    a.work p e k Z = a.work p e k (.addr 0) + (8 + 4 * a.waves) * Z.width := by
  simp only [work, entryCost, Boot.cost, price, totalCost, cost, Format.width_pair,
    Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_id]
  rw [Format.width_addr 0]
  ring

theorem work_bound (Z : Format) (X Y : ℕ) (hl : 1000 + 10 * a.m + 10 * Y ≤ X)
    (hW : 1 + p.W ≤ Y) (hw : 1 + p.w ^ p.power ≤ X) (hY : a.inflation * (1 + e + k) ≤ Y) :
    a.work p e k Z ≤ 2 ^ a.m * X ^ 218 + 2 ^ (a.m + a.h) * Y ^ 218 + (8 + 4 * a.waves) * Z.width := by
  rw [work_split]
  apply Nat.add_le_add_right
  have hi : a.inflation ≤ Y := (Nat.le_mul_of_pos_right _ (by omega)).trans hY
  have ha := (a.arity_bound e k).trans hY
  have h₀ := (a.entry_fits e k).trans ha
  have hs : 10000 ≤ Y ∧ a.coloringSize ≤ Y ∧ 2 ^ a.hops ≤ Y ∧ a.waves ≤ Y := by
    unfold inflation at hi
    generalize 2 ^ a.hops = z at hi ⊢
    omega
  let c : Rates := ⟨a.m, a.h, X, Y, hs.1, hl⟩
  have ht := (Nat.pow_le_pow_right (by decide : 0 < 2) a.degree_le_hops).trans hs.2.2.1
  have h₁ := a.entry_bound p e k (.addr 0) X Y hs.1 hl hW hw ht (by omega) hs.2.1
  have h₂ := a.price_bound p (a.entryWidth e k) k (.addr 0) X Y hs.1 hl hW hw hs.2.2.1
    (by unfold arity at ha; omega) hs.2.2.2
  rw [Format.width_addr, add_zero, pow_add] at h₁ h₂
  rw [pow_add]
  exact Rates.Paid.plus (show c.Host 217 _ from h₁) (show c.Host 215 _ from h₂)

end Unification.OmegaNetworks.Compression.Sphere.Surface.Local.Design
end

/-! # Initial shapes and scenarios for a grouped layer -/

noncomputable section
namespace Unification.OmegaNetworks.Compression.Rounds.Layer
open Assembly Coloring Routing.Private Sphere.Surface.Local SphereScale
variable {F K : Type} [Field F] [Field K] [Algebra K F] {x y : Wire}
    {a D T b d ℓ p l : ℕ} {θ L : ℝ}
    (P : Layer F x y) (B : P.template.Binning a D T (d * b) θ)
    (t : ∀ i, B.Trial (P.presents i) L)
    (sc : Scales ((4 * 5) ^ 300) ℓ D T (p ^ l) b d) (hK : SphereScale.Ready K ℓ D ((4 * 5) ^ 300) (p ^ l) b d)

abbrev panelRadius (D : ℕ) := 2 * D ^ 5 + 2

abbrev panelStates (ℓ : ℕ) := Σ i, ((t i).normal (panelRadius D)).Occupied → Shape (probes ℓ D) b d

abbrev panelWorld (i : P.panelStates B t ℓ) :=
  ((t i.1).normal (panelRadius D)).localWorld ((t i.1).atlas _) sc hK i.2

abbrev panelPort := B.Flags.pair (Fmt.payload B.target.m (P.groupedVolume B) P.height)

abbrev panelPayload (i : P.panelStates B t ℓ) (z : Val x) (w : Val y) : (P.panelPort B).obj :=
  ((P.masked B t (panelRadius D)).encode i.1 z w).2

end Unification.OmegaNetworks.Compression.Rounds.Layer
end

/-! # Movement schedules for a grouped layer -/

noncomputable section
namespace Unification.OmegaNetworks.Compression.Rounds.Layer

open Assembly Coloring Sphere.Surface.Local SphereScale
open scoped Classical
variable {F K : Type} [Field F] [Fintype F] [Field K] [Algebra K F] {x y : Wire}
    {a D T b d ℓ p l : ℕ} [ExpChar F p] {θ L : ℝ}
    (P : Layer F x y) (B : P.template.Binning a D T (d * b) θ)
    (t : ∀ i, B.Trial (P.presents i) L)

local notation "g" => ((4 * 5) ^ 300 : ℕ)
local notation "Cfg" => Input.design B.target g ℓ D b d p l
variable (sc : Scales g ℓ D T (p ^ l) b d) (hK : SphereScale.Ready K ℓ D g (p ^ l) b d)
    (hF : room ℓ D g *(2 * depth ℓ D g (p ^ l) (d * b) + 1) < Fintype.card F) (k : ℕ)

abbrev movedMenu := (Cfg).menuAt hF (Input.panelMenu B.target hK k) k (Cfg).waves le_rfl

abbrev moved : Snapshot.{1} F x y :=
  Sphere.Surface.Local.snapshot (P.panelWorld B t sc hK) (P.panelPort B) (P.panelPayload B t) (Cfg).waves (P.movedMenu B hK hF k)

def motionCalls := insert (Input.panelTable B.target sc k) ((Cfg).calls hF (Input.panelMenu B.target hK k) k)

theorem card_motionCalls : (P.motionCalls B sc hK hF k).card ≤ (Cfg).waves + 1 :=
  (Finset.card_insert_le ..).trans (Nat.succ_le_succ ((Cfg).card_calls ..))

variable {k} (q : Contraction.Prices F) {u : ℕ} {labels : Set (Table F)}

omit [Fintype F] [ExpChar F p] in
private theorem panelCity (i : P.panelStates B t ℓ) (v : Coloring.B B.target.m) (j : Coloring.B B.target.d) :
    (P.panelWorld B t sc hK i).atlas.graph v j ≠ v → ∃! l,
      (P.panelWorld B t sc hK i).atlas.graph ((P.panelWorld B t sc hK i).atlas.graph v j) l = v :=
  ((t i.1).atlas (panelRadius D)).reciprocal v j

omit [Field F] [Fintype F] [ExpChar F p] in
theorem panelWidth_eq (S : Scheme F) (G ℓ' D' b' d' p' l' k' : ℕ) :
    (Input.panelQuery S G ℓ' D' b' d' p' l' k').width =
    (Input.design S G ℓ' D' b' d' p' l').entryWidth S.ℓ k' := rfl

theorem movePanel (hk : Frame.budget F (Cfg).chart (Cfg).g (Cfg).H (Cfg).M (Cfg).D (Cfg).U ≤ 2 ^ k)
    (hw : B.target.m + (Cfg).hops ≤ q.w) (hu : (Cfg).arity B.target.ℓ k ≤ u)
    (ht : ↑(P.motionCalls B sc hK hF k) ⊆ labels) :
    Transforms F u labels
      (Sphere.Surface.Local.snapshot (P.panelWorld B t sc hK) (P.panelPort B) (P.panelPayload B t) 0
        (Input.panelMenu B.target hK k))
      (P.moved B t sc hK hF k) ((Cfg).price q ((Input.panelQuery B.target g ℓ D b d p l k).width) k (P.panelPort B)) := by
  have ha : 3 ≤ u := (Nat.le_add_right ..).trans hu
  have hb : 2 * (Cfg).maxWidth ((Input.panelQuery B.target g ℓ D b d p l k).width) k ≤ u := by
    rw [panelWidth_eq]
    exact (Nat.le_add_left ..).trans hu
  have ht' : ↑((Cfg).calls hF (Input.panelMenu B.target hK k) k) ⊆ labels := fun _ h => ht (Finset.mem_insert_of_mem h)
  have hu' : 0 < (Cfg).U := pow_pos sc.Dpos 5
  have h := priced_waves (a := Cfg) (e := (Input.panelQuery B.target g ℓ D b d p l k).width) (k := k) (P.panelWorld B t sc hK) (P.panelPort B) (P.panelPayload B t)
    hF (Input.panelMenu B.target hK k) q hk (P.panelCity B t sc hK)
    ha hu' hw hb ht'
  exact h

end Unification.OmegaNetworks.Compression.Rounds.Layer
end

/-! # The exterior rank of a pin in span order -/

noncomputable section
namespace Unification.OmegaNetworks.Compression.Assembly.Scheme

open Coloring Finset
open scoped Classical
variable {F : Type} (S : Scheme F) (r : S.format.obj)

/-- Exterior width preceding the given span on its station and side. -/
def skip (t : S.Span) :=
  ∑ i : B S.e with i < t.2 ∧ S.direction r (t.1, i) = S.direction r t, S.borderLen r (t.1, i)

theorem skip_gap {t u : S.Span} (hv : t.1 = u.1) (hd : S.direction r t = S.direction r u)
    (hlt : t.2 < u.2) : S.skip r t + S.borderLen r t ≤ S.skip r u := by
  obtain ⟨v, i⟩ := t
  obtain ⟨w, j⟩ := u
  change v = w at hv
  subst w
  change i < j at hlt
  let a (t : B S.e) := univ.filter (fun k => k < t ∧ S.direction r (v, k) = S.direction r (v, t))
  change (∑ k ∈ a i, S.borderLen r (v, k)) + S.borderLen r (v, i) ≤ ∑ k ∈ a j, S.borderLen r (v, k)
  rw [add_comm, ← sum_insert (f := fun k => S.borderLen r (v, k)) (show i ∉ a i by simp [a])]
  apply sum_le_sum_of_subset
  simp only [a, insert_subset_iff, mem_filter, mem_univ, true_and]
  refine ⟨⟨hlt, hd⟩, ?_⟩
  intro k hk
  simp only [mem_filter, mem_univ, true_and] at hk ⊢
  exact ⟨hk.1.trans hlt, hk.2.trans hd⟩

abbrev portIndex (z : S.Pin r) := (S.pattern r z.1.1).start z.1.1.2.2 z.1.2 + z.2.val

private theorem pin_lt {v : S.Vtx} {i j : B S.e} (hi : Fin (S.width r (v, i)))
    (hj : Fin (S.width r (v, j))) (h : S.direction r (v, i) = S.direction r (v, j)) (lt : i < j) :
    S.portIndex r ⟨(v, i), hi⟩ < S.portIndex r ⟨(v, j), hj⟩ := by
  have he := (S.pattern r v).start_left v.2.2 h lt
  exact ((Nat.add_lt_add_left hi.isLt _).trans_le he).trans_le (Nat.le_add_right ..)

private theorem sum_before {n : ℕ} (z : Fin n) :
    (∑ i : Fin n, if i.val < z.val then 1 else 0) = z.val := by
  rw [← sum_filter, ← card_eq_sum_ones, ← Fin.card_Iio z]
  congr 1
  ext i
  simp

private theorem count_span (v : S.Vtx) (j : B S.e) (t : Fin (S.width r (v, j)))
    (hj : S.peer r (v, j) = none) (i : B S.e) :
    (∑ k : Fin (S.width r (v, i)), if S.peer r (v, i) = none then
      if S.direction r (v, i) = S.direction r (v, j) ∧ S.portIndex r ⟨(v, i), k⟩ < S.portIndex r ⟨(v, j), t⟩
      then 1 else 0 else 0) =
      (if i < j ∧ S.direction r (v, i) = S.direction r (v, j) then S.borderLen r (v, i) else 0)
        + (if i = j then t.val else 0) := by
  rcases lt_trichotomy i j with ht|rfl|ht
  · by_cases hd : S.direction r (v, i) = S.direction r (v, j)
    · simp [ht, ht.ne, hd, S.pin_lt r _ t hd ht, borderLen]
    · simp [ht.ne, hd]
  · simp only [hj, ite_true, lt_self_iff_false, false_and, ite_false, zero_add, true_and, portIndex,
      Nat.add_lt_add_iff_left]
    exact sum_before t
  · by_cases hd : S.direction r (v, i) = S.direction r (v, j)
    · have hn (k) := (S.pin_lt r t k hd.symm ht).not_gt
      simp [ht.not_gt, ht.ne', hn]
    · simp [ht.ne', hd]

theorem skip_eq_card (z : S.exposed r) :
    Fintype.card {w : S.exposed r // w.val.1.1 = z.val.1.1 ∧ S.direction r w.val.1 = S.direction r z.val.1 ∧
      S.portIndex r w.val < S.portIndex r z.val} = S.skip r z.val.1 + z.val.2.val := by
  obtain ⟨⟨⟨v, j⟩, t⟩, hj⟩ := z
  let f (w : S.Pin r) := if w.1.1 = v ∧ S.direction r w.1 = S.direction r (v, j) ∧
    S.portIndex r w < S.portIndex r ⟨(v, j), t⟩ then 1 else 0
  rw [Fintype.card_subtype, card_eq_sum_ones, sum_filter]
  change (∑ w : S.exposed r, f w.val) = S.skip r (v, j) + t.val
  rw [← sum_subtype (univ.filter (fun w : S.Pin r => S.peer r w.1 = none)) mem_filter_univ f,
    sum_filter, Fintype.sum_sigma, Fintype.sum_prod_type, sum_eq_single v]
  · simp only [f, true_and, S.count_span r v j t hj, sum_add_distrib, sum_ite_eq', mem_univ, ite_true,
      skip, sum_filter]
  · intro w _ hw
    simp [f, hw]
  · simp

end Unification.OmegaNetworks.Compression.Assembly.Scheme
end

/-! # Exterior wire offsets in an ordered presentation -/

noncomputable section
namespace Unification.OmegaNetworks.Compression.Assembly.Scheme.Presentation
open Packing Transcript
open scoped Classical

variable {F : Type} [Field F] {x y : Wire} {S : Scheme F} {r : S.format.obj}
    {G : Diagram F x y} (p : S.Presentation r G) (h : p.Directed)

private theorem boundary_place (j : slots x ⊕ slots y) :
    (p.boundary j).val.1.1 = p.vertex (portEnd G j) := by
  cases j with
  | inl i => exact p.end_station (.inl (.inl i))
  | inr i => exact p.end_station (.inr (.inl i))

local notation "q" => p.toOrdered h
local notation "H" => p.ordered h

private theorem boundary_side (j : slots x ⊕ slots y) :
    S.direction r ((q).boundary j).val.1 = j.isRight := by
  have hh : (q).Directed := by unfold Directed; rw [p.ordered_ends h]; exact h
  cases j with
  | inl i => exact hh (.inl (.inl i))
  | inr i => exact hh (.inr (.inl i))

private theorem wire_index (v : (H).V) (i : Fin ((H).arity v)) :
    let e := (H).endAt ⟨v, i⟩
    i.val = (if e.isRight then wd ((H).table v).1 else 0) +
      S.portIndex r ((q).ends e) := by
  let pos : (H).Port v ≃ Fin ((H).arity v) := positions (.pair ((H).table v).1 ((H).table v).2.1)
  obtain ⟨j, rfl⟩ := pos.surjective i
  have ht : (H).endAt ⟨v, pos j⟩ = (H).portEquiv ⟨v, j⟩ := by
    change (H).portEquiv ⟨v, pos.symm (pos j)⟩ = _
    rw [pos.symm_apply_apply]
  dsimp only
  rw [ht, (q).toSeating.ends_at]
  let A := S.pattern r (p.vertex v)
  cases j with
  | inl t =>
    change _ = 0 + _
    rw [Nat.zero_add]
    exact A.position_left _ t
  | inr t =>
    exact congrArg (wd ((H).table v).1 + ·) (A.position_right _ t)

private theorem exterior_increasing {B : Type} (v : (H).V) (d : Bool)
    (pick : Boundary x y ⊕ (H).E → Option B) (f : B → (H).End)
    (spec : ∀ e b, pick ((H).endWire e) = some b → e = f b) (side : ∀ b, (f b).isRight = d) :
    List.Pairwise (fun a b => S.portIndex r ((q).ends (f a)) < S.portIndex r ((q).ends (f b)))
      ((List.ofFn ((H).wireAt v)).filterMap pick) := by
  rw [List.pairwise_filterMap, List.pairwise_ofFn]
  intro i j hij a ha b hb
  rw [Diagram.wireAt_eq] at ha hb
  have hi := p.wire_index h v i
  have hj := p.wire_index h v j
  dsimp only at hi hj
  rw [spec _ _ ha, side] at hi
  rw [spec _ _ hb, side] at hj
  omega

omit [Field F] in
private theorem rank_index {n : ℕ} (f : Fin n → S.exposed r) (v : S.Vtx) (d : Bool)
    (here : ∀ j, (f j).val.1.1 = v) (dir : ∀ j, S.direction r (f j).val.1 = d)
    (onto : ∀ w : S.exposed r, w.val.1.1 = v → S.direction r w.val.1 = d → ∃ j, f j = w)
    (mono : StrictMono (fun j => S.portIndex r (f j).val)) (i : Fin n) :
    i.val = S.skip r (f i).val.1 + (f i).val.2.val := by
  let A := {w : S.exposed r // w.val.1.1 = (f i).val.1.1 ∧
    S.direction r w.val.1 = S.direction r (f i).val.1 ∧ S.portIndex r w.val < S.portIndex r (f i).val}
  let cast (j : Fin i.val) := Fin.castLE i.isLt.le j
  let g (j : Fin i.val) : A :=
    ⟨f (cast j), (here _).trans (here i).symm, (dir _).trans (dir i).symm, mono (show cast j < i from j.isLt)⟩
  have bij : Function.Bijective g := by
    constructor
    · intro a b he
      have e : f (cast a) = f (cast b) := congrArg Subtype.val he
      have eq : cast a = cast b := by apply mono.injective; dsimp only; rw [e]
      exact Fin.ext (congrArg (fun i : Fin n => i.val) eq)
    · rintro ⟨w, hv, hd, ht⟩
      obtain ⟨j, rfl⟩ := onto w (hv.trans (here i)) (hd.trans (dir i))
      have lt : j < i := mono.lt_iff_lt.mp ht
      exact ⟨⟨j.val, lt⟩, Subtype.ext rfl⟩
  exact (Fintype.card_fin _).symm.trans ((Fintype.card_congr (Equiv.ofBijective g bij)).trans (S.skip_eq_card r (f i)))

private theorem exterior_skip {B : Type} (v : (H).V) (d : Bool)
    (push : B → slots x ⊕ slots y) (rows : List B)
    (side : ∀ b, (push b).isRight = d)
    (onto : ∀ c, c.isRight = d → ∃ b, push b = c)
    (mem : ∀ b, b ∈ rows ↔ portEnd (H) (push b) = v)
    (incr : rows.Pairwise (fun a b => S.portIndex r ((q).boundary (push a)).val <
      S.portIndex r ((q).boundary (push b)).val)) (i : Fin rows.length) :
    let e := ((q).boundary (push (rows.get i))).val
    e.1.1 = p.vertex v ∧ S.direction r e.1 = d ∧ i.val = S.skip r e.1 + e.2.val := by
  let f (j : Fin rows.length) := (q).boundary (push (rows.get j))
  have here (j : Fin rows.length) : (f j).val.1.1 = (q).vertex v := by
    unfold f
    rw [boundary_place, (mem _).mp (rows.get_mem j)]
  have dir (j : Fin rows.length) : S.direction r (f j).val.1 = d :=
    (p.boundary_side h _).trans (side _)
  have mono : StrictMono (fun j => S.portIndex r (f j).val) :=
    fun _ _ h => (List.pairwise_iff_get.mp incr) _ _ h
  refine ⟨here i, dir i, rank_index f _ _ here dir ?_ mono i⟩
  intro w hv hd
  obtain ⟨c, rfl⟩ := (q).boundary.surjective w
  obtain ⟨b, rfl⟩ := onto c ((p.boundary_side h c).symm.trans hd)
  have hb : b ∈ rows := (mem b).mpr ((q).vertex.injective ((boundary_place (q) _).symm.trans hv))
  obtain ⟨j, rfl⟩ := List.get_of_mem hb
  exact ⟨j, rfl⟩

theorem skipLeft (v : (H).V) (i : Fin ((H).extLeft v).length) :
    let e := ((q).boundary (.inl (((H).extLeft v).get i))).val
    e.1.1 = p.vertex v ∧ S.direction r e.1 = false ∧ i.val = S.skip r e.1 + e.2.val := by
  refine p.exterior_skip h v false Sum.inl _ (fun _ => rfl) ?_ ((H).mem_extLeft v) ?_ i
  · rintro (a|b) <;> simp
  · apply p.exterior_increasing h v false Diagram.pickLeft (fun a => .inl (.inl a)) _ (fun _ => rfl)
    rintro ((a|e)|(b|e)) t <;> simp [Diagram.endWire, Diagram.pickLeft]

theorem skipRight (v : (H).V) (i : Fin ((H).extRight v).length) :
    let e := ((q).boundary (.inr (((H).extRight v).get i))).val
    e.1.1 = p.vertex v ∧ S.direction r e.1 = true ∧ i.val = S.skip r e.1 + e.2.val := by
  refine p.exterior_skip h v true Sum.inr _ (fun _ => rfl) ?_ ((H).mem_extRight v) ?_ i
  · rintro (a|b) <;> simp
  · apply p.exterior_increasing h v true Diagram.pickRight (fun a => .inr (.inl a)) _ (fun _ => rfl)
    rintro ((a|e)|(b|e)) t <;> simp [Diagram.endWire, Diagram.pickRight]

end Unification.OmegaNetworks.Compression.Assembly.Scheme.Presentation
end

/-! # Computing the bounded local view of a grouped host -/

noncomputable section
namespace Unification.OmegaNetworks.Compression.Assembly.Boot
open Coloring Neighborhood
variable {F : Type} [Field F] {I : Type*} {u m d h r s e k v n : ℕ} {L : Set (Table F)}

local notation "P" => source m d h e k
local notation "A" => own d r s e k
local notation "O" => Fmt.rows m d h A
local notation "Q" => query d r s e k
local notation "Y" => Fmt.rows m d h Q

private theorem map_colored (hu : 3 ≤ u) (hr : 0 < r) (hs : 0 < s) :
    Map F u L P O (colored r s) (paintCost m d r + paintCost m d s + 100 * (O).width) := by
  let X := (P).pair ((Neighborhood.Rows m d).pair (Neighborhood.Rows m d))
  let Z := (P).pair ((Colors m ((d + 1) * r)).pair (Colors m ((d + 1) * s)))
  let start : (P).obj → X.obj := fun z => (z, fun i => (z.1 i).1, fun i => (z.1 i).1)
  let pin : X.pins → (P).pins
    | .inl j => j
    | .inr (.inl (i, j)) => .inl (i, .inl j)
    | .inr (.inr (i, j)) => .inl (i, .inl j)
  have pre : Circuit F P X start ((P).width + 2 * X.width) :=
    Circuit.project pin (by rintro x (j|⟨i, j⟩|⟨i, j⟩) <;> rfl)
  let finish : Z.obj → (O).obj := fun z i =>
    ((z.1.1 i).1, fun j => ((z.1.1 i).2 j, z.2.1 i, z.2.2 i, z.1.2 i j))
  let out : (O).pins → Z.pins
    | (i, .inl j) => .inl (.inl (i, .inl j))
    | (i, .inr (j, .inl k)) => .inl (.inl (i, .inr (j, k)))
    | (i, .inr (_, .inr (.inl k))) => .inr (.inl (i, k))
    | (i, .inr (_, .inr (.inr (.inl k)))) => .inr (.inr (i, k))
    | (i, .inr (j, .inr (.inr (.inr k)))) => .inl (.inr (i, j, k))
  have post : Circuit F Z O finish (Z.width + 2 * (O).width) :=
    Circuit.project out (by rintro x ⟨i, j|⟨j, k|k|k|k⟩⟩ <;> rfl)
  have pair := (paint (L := L) m d r hr hu).par (paint m d s hs hu)
  have mid := (Map.circuit hu (Circuit.id F P)).par pair
  have comp := ((Map.circuit hu pre).comp mid).comp (Map.circuit hu post)
  have hw : (P).width ≤ (O).width := by
    simp only [source, Fmt.rows, selectors, own, Format.width_pair, Format.width_vec, mul_add]
    omega
  have hx : X.width ≤ 3 * (O).width := by
    simp only [X, Format.width_pair] at hw ⊢
    have hp : (Neighborhood.Rows m d).width ≤ (O).width := by
      simp only [Neighborhood.Rows, Fmt.rows, Format.width_vec, Format.width_pair, mul_add]; omega
    omega
  have hz : Z.width ≤ 3 * (O).width := by
    have w (q : ℕ) : (Colors m q).width ≤ (Format.vec m (.vec h (.addr (q + 1)))).width := by
      simp only [Colors, Format.width_vec]
      exact Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_left _ (by positivity))
    have h₁ := w ((d + 1) * r)
    have h₂ := w ((d + 1) * s)
    simp only [Z, Fmt.rows, own, Format.width_pair, Format.width_vec, mul_add] at *
    omega
  exact comp.mono (by omega)

private theorem computes_around (hu : 3 ≤ u) (hr : 0 < r) (hs : 0 < s)
    (ht : Access F u L (m + d) v n) (hv : 2 ^ h * (A).width ≤ v)
    (z : I → (P).obj) (sym : ∀ i, Fmt.Reciprocal (.vec h (.addr e)) (z i).1) :
    Computes F u L P Y z (around r s ∘ z) (fun _ => 1)
      (paintCost m d r + paintCost m d s + gatherCost m d v n + 200 * (Y).width) := by
  let G := Format.vec h A
  let V := Format.vec m (.vec d G)
  let X := (O).pair V
  let y := colored r s ∘ z
  have pre := Computes.of_map (x := z) (y := y) (map_colored (L := L) hu hr hs) (fun _ => rfl)
  have get := gather_neighbors G hu ht ((Format.width_vec _ _).le.trans hv) y (fun i => sym i)
  have stay := Computes.of_map (x := y) (Map.circuit (L := L) hu (Circuit.id F O)) (fun _ => rfl)
  have mid := pre.comp (Computes.pair hu stay get)
  let f : X.obj → (Y).obj := fun x i => ((x.1 i).1, fun j => ((x.1 i).2 j, fun l => x.2 i l j))
  let pin : (Y).pins → X.pins
    | (i, .inl j) => .inl (i, .inl j)
    | (i, .inr (j, .inl k)) => .inl (i, .inr (j, k))
    | (i, .inr (j, .inr (l, k))) => .inr (i, l, j, k)
  have hp : Circuit F X Y f (X.width + 2 * (Y).width) :=
    Circuit.project pin (by rintro x ⟨i, j|⟨j, k|⟨l, k⟩⟩⟩ <;> rfl)
  have all := mid.comp (Computes.of_map (y := around r s ∘ z) (Map.circuit hu hp) (fun _ => rfl))
  simp only [mul_one] at all
  have hw : X.width = (Y).width := by
    simp only [X, V, G, Fmt.rows, query, Format.width_pair, Format.width_vec]
    ring
  have hw' : (O).width ≤ X.width := by simp only [X, Format.width_pair]; omega
  exact all.mono (by omega)

/-- Include room for contracting the selectors and keeping the exterior
payload. The host address is exchanged only once per neighbor. -/
theorem computes (hu : 3 ≤ u) (hr : 0 < r) (hs : 0 < s)
    (ht : Access F u L (m + d) v n) (hv : 2 ^ h * (A).width ≤ v)
    (z : I → (P).obj) (sym : ∀ i, Fmt.Reciprocal (.vec h (.addr e)) (z i).1)
    (f : (Q).obj → (Format.addr (Q).width).obj) (w : (Q).obj → F)
    (hw : 2 * (Q).width ≤ u) (hg : weightTable f w ∈ L) (Z : Format) :
    ∃ a, Computes F u L P (Fmt.rows m d h (.addr (Q).width))
      z (Fmt.update f ∘ around r s ∘ z) (Fmt.weight w ∘ around r s ∘ z) a ∧
      a + 4 * (selectors m h k).width + 4 * Z.width ≤ cost m d h r s e k v n Z := by
  have he := computes_around hu hr hs ht hv z sym
  have call := computes_update f w hu (by rw [Format.width_addr, ← two_mul]; exact hw) hg (around r s ∘ z)
  have hh := he.comp call
  simp only [one_mul] at hh
  refine ⟨_, hh, ?_⟩
  have hk : k + 1 ≤ (Q).width := by
    simp only [query, own, Format.width_pair, Format.width_vec, Format.width_addr]
    rw [Format.width_addr]
    omega
  have hk' := Nat.mul_le_mul_left (2 ^ m) (Nat.mul_le_mul_left (2 ^ h) hk)
  simp only [cost, updateCost, Fmt.rows, selectors, Format.width_pair, Format.width_vec, Format.width_addr,
    mul_add, mul_one] at hk' ⊢
  rw [mul_left_comm (2 ^ m) 4]
  omega

end Unification.OmegaNetworks.Compression.Assembly.Boot
end

/-! # From a grouped layer to the first wave -/

noncomputable section
namespace Unification.OmegaNetworks.Compression.Rounds.Layer
open Assembly Coloring Routing.Private Sphere.Surface.Local SphereScale
open scoped Classical
variable {F K : Type} [Field F] [Field K] [Algebra K F] {x y : Wire}
    {a D T b d ℓ p l : ℕ} {θ L : ℝ}
    (P : Layer F x y) (B : P.template.Binning a D T (d * b) θ)
    (t : ∀ i, B.Trial (P.presents i) L)
    (sc : Scales ((4 * 5) ^ 300) ℓ D T (p ^ l) b d) (hK : SphereScale.Ready K ℓ D ((4 * 5) ^ 300) (p ^ l) b d)
    {k u v n : ℕ} {labels : Set (Table F)}

private theorem selector_sum {I : Type} [Fintype I] {A C Z : Format} [Fintype C.obj]
    (sel : Transcript.Selector I C.obj) (z : Z.obj) (fn : C.obj → A.obj → F)
    (out : C.obj → A.obj) (weight : C.obj → F)
    (he : ∀ c v, fn c v = if out c = v then weight c else 0)
    (hw : ∀ c, weight c = (sel.read c).elim 0 (fun _ => 1)) (u : (A.pair Z).obj) :
    (∑ c, fn c u.1) * (if z = u.2 then 1 else 0) =
      ∑ i, @ite F ((out (sel.write i), z) = u) (Classical.propDecidable _) 1 0 := by
  obtain ⟨q, w⟩ := u
  have term (c : C.obj) : fn c q =
      (sel.read c).elim 0 (fun i => if out (sel.write i) = q then 1 else 0) := by
    rw [he, hw]
    cases h : sel.read c with
    | none => simp
    | some i => rw [(sel.valid c i).mp h]; rfl
  simp only [term, Transcript.Selector.sum, Prod.mk.injEq]
  by_cases h : z = w <;> simp [h]

section Kernel
variable {g : ℕ} (S : Scheme F) (sc' : Scales g ℓ D T (p ^ l) b d) (Z : Format)
local notation "Cfg" => Input.design S g ℓ D b d p l
local notation "R" => panelRadius D
local notation "Q" => horizon (D ^ 5) (Design.waves Cfg) 0
local notation "Query" => Input.panelQuery S g ℓ D b d p l k
local notation "Out" => Design.port Cfg (Format.width Query)

private theorem panel_kernel {J : Type*} (inp : J → S.format.obj)
    (recip : ∀ j, Fmt.Reciprocal (.vec S.h (.addr S.ℓ)) (inp j))
    (choices : J → Type) [∀ i, Fintype (choices i)]
    (sel : ∀ i, Transcript.Selector (choices i) (Boot.selectors S.m S.h k).obj)
    (valid : ∀ i c, Fmt.weight (Input.panelGuard S sc' k) (Input.panelAround S sc' (inp i) c) =
        ((sel i).read c).elim 0 (fun _ => 1))
    (hu : 3 ≤ u) (ht : Access F u labels (S.m + S.d) v n)
    (hv : 2 ^ S.h * (Boot.own S.d R Q S.ℓ k).width ≤ v)
    (hw : 2 * (Query).width ≤ u) (hg : Input.panelTable S sc' k ∈ labels) :
    ∃ f, Kernel F u labels (S.format.pair Z) ((Out).pair Z) f
      (Boot.cost S.m S.d S.h R Q S.ℓ k v n Z) ∧
      ∀ i w q, f (inp i, w) q = ∑ j, @ite F ((Input.panelTape S sc' (inp i) ((sel i).write j), w) = q)
        (Classical.propDecidable _) 1 0 := by
  let C := Boot.selectors S.m S.h k
  let z : J × C.obj → (Boot.source S.m S.d S.h S.ℓ k).obj := fun i => (inp i.1, i.2)
  have hr : 0 < R := Nat.succ_pos _
  have hs : 0 < Q := Nat.succ_pos _
  obtain ⟨_, ⟨f, hf, he⟩, hc⟩ := Boot.computes hu hr hs ht hv z
    (fun i => recip i.1) (Design.number Query) (Input.panelGuard S sc' k) hw hg Z
  let _ := Fintype.ofFinite C.obj
  have ker := (Kernel.sum_hidden (C := C) hu hf).par (Map.circuit hu (Circuit.id F Z))
  refine ⟨_, ker.mono hc, fun i w q => ?_⟩
  exact selector_sum (A := Out) (Z := Z) (C := C) (sel i)
    w (fun c => f (z (i, c))) (Input.panelTape S sc' (inp i))
    (fun c => Fmt.weight (Input.panelGuard S sc' k) (Input.panelAround S sc' (inp i) c))
    (fun c v => he (i, c) v) (valid i) q

end Kernel

local notation "S" => B.target
local notation "Cfg" => Input.design S ((4 * 5) ^ 300) ℓ D b d p l
local notation "R" => panelRadius D
local notation "Q" => horizon (D ^ 5) (Design.waves Cfg) 0
local notation "Query" => Input.panelQuery S ((4 * 5) ^ 300) ℓ D b d p l k
local notation "Z" => P.panelPort B

/-- One exact expansion for all states of a grouped layer, without
inspecting or rearranging their exterior payload. -/
theorem installPanel (hk : initialChoices ℓ D b d ≤ 2 ^ k) (hu : 3 ≤ u)
    (ht : Access F u labels ((S).m + (S).d) v n) (hv : 2 ^ (S).h * (Boot.own (S).d R Q (S).ℓ k).width ≤ v)
    (hw : 2 * (Query).width ≤ u) (hg : Input.panelTable S sc k ∈ labels) :
    Transforms F u labels (P.masked B t R)
      (Sphere.Surface.Local.snapshot (P.panelWorld B t sc hK) Z (P.panelPayload B t) 0 (Input.panelMenu S hK k))
      (Boot.cost (S).m (S).d (S).h R Q (S).ℓ k v n Z) := by
  have hr : 2 ≤ R := Nat.le_add_left _ _
  let choices (i : P.State) := ((t i).normal R).Occupied → Shape (probes ℓ D) b d
  let sel (i : P.State) := ((t i).normal R).panelSelector ((t i).atlas R) hk
  obtain ⟨f, hf, he⟩ := panel_kernel S sc Z (fun i => B.data (P.data i))
    (fun i => ((t i).atlas R).reciprocal) choices sel
    (fun i c => ((t i).normal R).panelWeight ((t i).atlas R) sc ((t i).placed R) hk c)
    hu ht hv hw hg
  refine ⟨f, hf, fun i => ?_⟩
  let I := (t i).normal R
  let H := (t i).atlas R
  let next (s : I.Occupied → Shape (probes ℓ D) b d) :=
    I.panelCode H sc hK s ((t i).placed R) ((t i).ranks R hr) hk
  refine ⟨_, inferInstance, fun s => ⟨⟨i, s⟩, next s⟩, fun _ => 1, ?_, ?_⟩
  · intro z w
    simp only [one_mul]
    exact I.start_sum H sc hK z w
  · intro r w q
    refine (he i ((P.masked B t R).encode i r w).2 q).trans ?_
    refine Finset.sum_congr rfl fun s _ => ?_
    simp only [Sphere.Surface.Local.snapshot, panelPayload, next, Input.panelCode]
    rfl

end Unification.OmegaNetworks.Compression.Rounds.Layer
end
