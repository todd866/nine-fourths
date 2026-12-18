-- SPDX-License-Identifier: Apache-2.0
-- Adapted to the local network namespace and list estimates.
import Unification.OmegaNetworks.HardRepost

/-!
# Quantitative contract for one encoded contraction or reset

A phase reduces block height by exactly `r`. Its constants are
independent of the number of hosts and blocks. Only the charge on
long addresses can involve a polynomial of the global width `w`.
-/

noncomputable section
namespace Unification.OmegaNetworks.BatchDescent
open Assembly Packing

structure Budget where
  load : ℕ
  tag : ℕ
  reach : ℕ
  width : ℝ
  mass : ℝ

variable {F : Type} [Field F] {x y : Wire} {S : Setup F x y} {T : Template F} {u : ℕ}

/-- Choose an artificially large full degree so noncore marks cannot
propagate. Only the small core graph needs to be stored. -/
def degreeBound (S : Setup F x y) (T : Template F) (Δ : ℕ) := Δ + 2 ^ S.h + 2 ^ T.scheme.m

structure Ready (Δ : ℕ) (P : Budget) (s : Snapshot.Data S T u) : Prop where
  live : Nonempty s.G.V
  neutral : s.Neutral
  tagged : s.Tagged P.tag
  bounded : s.G.Bounded Δ (degreeBound S T Δ) (P.load * S.z)
  tracks : S.first.Tracks s.G P.reach
  width : (s.G.X : ℝ) ≤ P.width
  mass : (s.G.mass : ℝ) ≤ P.mass

abbrev frame (S : Setup F x y) (T : Template F) (u Δ : ℕ) (P : Budget) :=
  Snapshot.restrict (Ready (S := S) (T := T) (u := u) Δ P)

namespace Phase

def base (S : Setup F x y) (r : ℕ) (P : Budget) :=
  100 + 2 ^ r + S.h + Nat.clog 2 (1 + S.U) + 2 ^ S.discount + P.load + S.d

def rate (S : Setup F x y) (T : Template F) (r : ℕ) (P : Budget) :=
  base S r P + 2 ^ T.scheme.e + Nat.clog 2 (1 + T.scheme.ℓ)

def short (S : Setup F x y) (T : Template F) (r : ℕ) (P : Budget) :=
  rate S T r P + T.count + T.scheme.ℓ + P.tag

def after (S : Setup F x y) (T : Template F) (r : ℕ) (P : Budget) (K : ℕ) (ρ C σ : ℝ) : Budget :=
  ⟨K * P.load, P.tag + (rate S T r P) ^ K, K * P.reach,
    ρ * P.width + C * (S.fringe.Z + σ), P.mass + 2 * P.width⟩

/-- Preconditions shared by all encoded inputs at a phase boundary. -/
structure Input (S : Setup F x y) (T : Template F) (P : Budget) (w r b u v d K : ℕ)
    (σ : ℝ) : Prop where
  trivalent : S.G.Trivalent
  zpos : 0 < S.z
  vpos : 0 < v
  divides : S.z ∣ v
  units : u = b * v
  initial : u ∣ S.U
  ceiling : u ≤ S.U
  load : u ≤ P.load * S.z
  group : r ≤ T.scheme.h
  height : T.scheme.h ≤ S.h
  room : K ≤ 2 ^ r
  positive : 0 < K
  degree : T.scheme.d ≤ d
  core : T.full = false
  single : T.scheme.k = 0
  names : S.e ≤ 3 * w
  lower : w ≤ T.scheme.m
  upper : T.scheme.m + K * (S.h + 1) ≤ 2 * w
  small : (short S T r P) ^ K ≤ w / 4
  origins : 3 * (K * P.reach) ≤ S.d
  reach : 0 < P.reach
  width : 0 ≤ P.width
  mass : 0 ≤ P.mass
  history : P.mass + 2 * P.width ≤ S.cap
  slack : K * (P.load * S.z : ℕ) * (2 ^ (T.scheme.m + T.scheme.h) : ℕ) ≤ σ * (2 : ℝ) ^ r

structure Output (S : Setup F x y) (T : Template F) (P : Budget) (w r u v Δ Δ' d' K : ℕ)
    (ρ C σ : ℝ) where
  next : Template F
  height : next.scheme.h + r = T.scheme.h
  lower : T.scheme.m ≤ next.scheme.m
  upper : next.scheme.m ≤ T.scheme.m + r + K
  degree : next.scheme.d ≤ d'
  core : next.full = false
  single : next.scheme.k = 0
  spans : 2 ^ next.scheme.e ≤ (base S r P) ^ K
  counters : next.count ≤ (base S r P) ^ K
  bits : next.scheme.ℓ ≤ (1 + P.tag) * (rate S T r P) ^ K
  labels : Finset (Table F)
  few : labels.card ≤ (short S T r P) ^ K
  small : ∀ k ∈ labels, Processor.arity k ≤ (short S T r P) ^ K
  scale : ℕ
  size : ℕ
  cost : size ≤ 2 ^ T.scheme.m * (100 + w + short S T r P) ^ K +
    2 ^ (T.scheme.m + T.scheme.h) * (short S T r P) ^ K
  transfer : Transforms F scale (Allowed F w ∪ (labels : Set (Table F)))
    (frame S T u Δ P) (frame S next v Δ' (after S T r P K ρ C σ)) size

end Phase

def Phase (F : Type) [Field F] (Δ Δ' d d' b K : ℕ) (ρ C : ℝ) : Prop :=
  ∀ {x y : Wire} (S : Setup F x y) (T : Template F) (P : Budget)
    (w r u v : ℕ) (σ : ℝ), Phase.Input S T P w r b u v d K σ →
    Nonempty (Phase.Output S T P w r u v Δ Δ' d' K ρ C σ)

end Unification.OmegaNetworks.BatchDescent
end

/-! # A common domain for bounds uniform in the host and block counts -/

noncomputable section
namespace Unification.OmegaNetworks.BatchDescent.Phase
open Assembly Packing

structure Case (F : Type) [Field F] (b d : ℕ) where
  x : Wire
  y : Wire
  S : Setup F x y
  T : Template F
  R : Budget
  w : ℕ
  r : ℕ
  u : ℕ
  v : ℕ
  K : ℕ
  σ : ℝ
  h : Input S T R w r b u v d K σ

namespace Case
variable {F : Type} [Field F] {b d : ℕ} (i : Case F b d)

abbrev m := i.T.scheme.m
abbrev height := i.T.scheme.h
abbrev a := i.height - i.r
abbrev n := i.height - i.a
abbrev base := Phase.base i.S i.r i.R
abbrev rate := Phase.rate i.S i.T i.r i.R
abbrev short := Phase.short i.S i.T i.r i.R
abbrev long := 100 + i.w + i.short

theorem n_eq : i.n = i.r := Nat.sub_sub_self i.h.group

private theorem nonneg (i : Case F b d) : 0 ≤ 2 ^ i.r ∧ 0 ≤ 2 ^ i.S.discount ∧ 0 ≤ 2 ^ i.T.scheme.e :=
  ⟨Nat.zero_le _, Nat.zero_le _, Nat.zero_le _⟩

theorem base_two : 2 ≤ i.base := by unfold base Phase.base; have := nonneg i; omega
theorem base_rate : i.base ≤ i.rate := by unfold rate Phase.rate base; have := nonneg i; omega
theorem rate_short : i.rate ≤ i.short := by unfold short Phase.short rate; omega
theorem short_long : i.short ≤ i.long := Nat.le_add_left ..
theorem rate_two : 2 ≤ i.rate := i.base_two.trans i.base_rate
theorem short_two : 2 ≤ i.short := i.rate_two.trans i.rate_short
theorem long_two : 2 ≤ i.long := i.short_two.trans i.short_long

abbrev Base (f : Case F b d → ℕ) := Poly base f
abbrev Rate (f : Case F b d → ℕ) := Poly rate f
abbrev Short (f : Case F b d → ℕ) := Poly short f
abbrev Long (f : Case F b d → ℕ) := Poly long f

variable {f : Case F b d → ℕ}
theorem Base.rate (h : Base f) : Rate f := h.grow base_rate
theorem Rate.short (h : Rate f) : Short f := h.grow rate_short
theorem Short.long (h : Short f) : Long f := h.grow short_long

local notation "I" => Case F b d

theorem base_const (c : ℕ) : Base (fun _ : I => c) := Poly.const base_two c
theorem rate_const (c : ℕ) : Rate (fun _ : I => c) := Poly.const rate_two c
theorem short_const (c : ℕ) : Short (fun _ : I => c) := Poly.const short_two c
theorem long_const (c : ℕ) : Long (fun _ : I => c) := Poly.const long_two c

theorem blocks : Base (fun i : I => 2 ^ i.r) :=
  Poly.of_le base_two (fun i => by unfold base Phase.base; have := nonneg i; omega)
theorem levels : Base (fun i : I => i.S.h) :=
  Poly.of_le base_two (fun i => by unfold base Phase.base; have := nonneg i; omega)
theorem units : Base (fun i : I => Nat.clog 2 (1 + i.S.U)) :=
  Poly.of_le base_two (fun i => by unfold base Phase.base; have := nonneg i; omega)
theorem discount : Base (fun i : I => 2 ^ i.S.discount) :=
  Poly.of_le base_two (fun i => by unfold base Phase.base; have := nonneg i; omega)
theorem load : Base (fun i : I => i.R.load) :=
  Poly.of_le base_two (fun i => by unfold base Phase.base; have := nonneg i; omega)
theorem lanes : Base (fun i : I => i.S.d) :=
  Poly.of_le base_two (fun i => by unfold base Phase.base; have := nonneg i; omega)
theorem spans : Rate (fun i : I => 2 ^ i.T.scheme.e) :=
  Poly.of_le rate_two (fun i => by unfold rate Phase.rate; have := nonneg i; omega)
theorem lengths : Rate (fun i : I => Nat.clog 2 (1 + i.T.scheme.ℓ)) :=
  Poly.of_le rate_two (fun i => by unfold rate Phase.rate; have := nonneg i; omega)
theorem counters : Short (fun i : I => i.T.count) :=
  Poly.of_le short_two (fun i => by unfold short Phase.short; omega)
theorem bits : Short (fun i : I => i.T.scheme.ℓ) :=
  Poly.of_le short_two (fun i => by unfold short Phase.short; omega)
theorem tags : Short (fun i : I => i.R.tag) :=
  Poly.of_le short_two (fun i => by unfold short Phase.short; omega)
theorem world : Long (fun i : I => i.w) :=
  Poly.of_le long_two (fun i => by unfold long; omega)
theorem hosts : Long (fun i : I => i.m) :=
  ((long_const 2).mul world).mono (fun i => (Nat.le_add_right ..).trans i.h.upper)
theorem groups : Base (fun i : I => i.a) :=
  levels.mono fun i => (Nat.sub_le ..).trans i.h.height
theorem tiles : Base (fun i : I => 2 ^ i.n) := by simpa only [n_eq] using (blocks : Base (fun i : I => _))
theorem slots : Base (fun i : I => 2 ^ i.T.scheme.d) :=
  (base_const (2 ^ d)).mono fun i => Nat.pow_le_pow_right (by decide) i.h.degree

end Case
end Unification.OmegaNetworks.BatchDescent.Phase
end

/-!
# Charges on host addresses and short block records

Multiplication by a short quantity is allowed in both terms of the
budget. Multiplication by the world size is confined to the first.
-/

noncomputable section
namespace Unification.OmegaNetworks.BatchDescent.Phase.Case
variable {F : Type} [Field F] {b d : ℕ}
local notation "I" => Case F b d

def Mixed (j f : I → ℕ) : Prop :=
  ∃ k : ℕ, ∀ i, f i ≤ 2 ^ (j i) * i.long ^ k + 2 ^ (j i + i.height) * i.short ^ k

abbrev Cost (f : I → ℕ) := Mixed m f
abbrev Row (f : I → ℕ) := Mixed (fun _ => 0) f

variable {j f g n : Case F b d → ℕ}

namespace Mixed

theorem mono (h : Mixed j f) (hg : ∀ i, g i ≤ f i) : Mixed j g :=
  let ⟨k, hk⟩ := h
  ⟨k, fun i => (hg i).trans (hk i)⟩

theorem add (h : Mixed j f) (h' : Mixed j g) : Mixed j (fun i => f i + g i) := by
  obtain ⟨l, hl⟩ := h
  obtain ⟨k, hk⟩ := h'
  refine ⟨max l k + 1, fun i => (Nat.add_le_add (hl i) (hk i)).trans ?_⟩
  rw [add_add_add_comm, ← mul_add, ← mul_add]
  exact Nat.add_le_add (Nat.mul_le_mul_left _ (Poly.pow_sum i.long_two ..))
    (Nat.mul_le_mul_left _ (Poly.pow_sum i.short_two ..))

theorem mul (h : Mixed j f) (h' : Short g) : Mixed j (fun i => f i * g i) := by
  obtain ⟨l, hl⟩ := h
  obtain ⟨k, hk⟩ := h'.bound
  refine ⟨l + k, fun i => (Nat.mul_le_mul (hl i) (hk i)).trans ?_⟩
  simp only [add_mul, mul_assoc, pow_add]
  gcongr
  exact i.short_long

theorem left (h : Mixed j f) (h' : Short g) : Mixed j (fun i => g i * f i) :=
  (h.mul h').mono fun _ => le_of_eq (mul_comm ..)

theorem scale (h : Mixed j f) (k : ℕ) : Mixed j (fun i => k * f i) := h.left (short_const k)

theorem long (j : I → ℕ) (h : Long f) : Mixed j (fun i => 2 ^ (j i) * f i) :=
  let ⟨k, hk⟩ := h.bound
  ⟨k, fun i => (Nat.mul_le_mul_left _ (hk i)).trans (Nat.le_add_right ..)⟩

theorem short (j : I → ℕ) (h : Short f) : Mixed j (fun i => 2 ^ (j i + i.height) * f i) :=
  let ⟨k, hk⟩ := h.bound
  ⟨k, fun i => (Nat.mul_le_mul_left _ (hk i)).trans (Nat.le_add_left ..)⟩

end Mixed

theorem Long.row (h : Long f) : Row f := by
  simpa only [pow_zero, one_mul] using Mixed.long (fun _ => 0) h

theorem Short.blocks (h : Short f) : Row (fun i => 2 ^ i.height * f i) := by
  simpa only [zero_add] using Mixed.short (fun _ => 0) h

theorem Short.groups (h : Short f) : Row (fun i => 2 ^ i.a * f i) :=
  h.blocks.mono (fun i => Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) (Nat.sub_le ..)))

theorem Row.hosts (h : Row f) : Cost (fun i => 2 ^ i.m * f i) := by
  obtain ⟨k, hk⟩ := h
  refine ⟨k, fun i => ?_⟩
  simpa only [pow_zero, one_mul, zero_add, mul_add, ← mul_assoc, ← pow_add] using Nat.mul_le_mul_left (2 ^ i.m) (hk i)

theorem Row.expand (h : Row f) (h' : Short (fun i => 2 ^ n i)) :
    Cost (fun i => 2 ^ (i.m + n i) * f i) := by
  simpa only [pow_add, mul_assoc] using Row.hosts (h.left h')

theorem Row.cost (h : Row f) : Cost f :=
  h.hosts.mono fun _ => Nat.le_mul_of_pos_left _ (by positivity)

end Unification.OmegaNetworks.BatchDescent.Phase.Case
end

/-! # Polynomial cost of the new table controls after a host reset -/

noncomputable section
namespace Unification.OmegaNetworks.BatchDescent.Phase.Case
open Coloring Assembly History

variable {F : Type} [Field F] [Fintype F] {b d : ℕ}
local notation "I" => Case F b d

theorem reset_overhead {e : I → ℕ} (he : Rate (fun i => 2 ^ (e i))) :
    Rate (fun i => Reset.overhead i.T.scheme (e i)) := by
  have hl : Rate (fun i : I => Dense.used i.T.scheme.ℓ) := by
    simpa only [Dense.used, Nat.add_comm] using (lengths : Rate (fun i : I => _))
  have hk : Rate (fun i : I => 1 + i.T.scheme.k) :=
    (rate_const 1).mono fun i => by rw [i.h.single, Nat.add_zero]
  have hy := he.of_exp.add (rate_const 1)
  have ht := (((he.add he).add (rate_const 1)).pow 3).mul (rate_const 8)
  have hc := ht.mul (rate_const (Nat.clog 2 (Fintype.card F)))
  have hh := (hy.add (he.mul (hk.add (spans.mul hy)))).add hc
  refine (hh.add (he.mul hl)).mono fun i => ?_
  simp only [Reset.overhead, Reset.shapeWidth, Reset.tripleCost, Reset.Addr, B, Fintype.card_sum, Fintype.card_fin]
  rfl

theorem reset_added {n e k : I → ℕ} (hn : Rate n) (he : Rate (fun i => 2 ^ (e i))) (hk : Rate k) :
    Rate (fun i => (Post.headerFmt (n i) (e i) (k i)).width + Reset.overhead i.T.scheme (e i)) := by
  have one := (rate_const 1 : Rate (fun _ : I => _))
  refine ((one.add (he.mul (hk.add (one.add (one.add (hn.add he.of_exp)))))).add
    (reset_overhead he)).mono fun i => ?_
  simp only [Post.headerFmt, Post.field, Format.width_pair, Format.width_vec, Format.width_addr]
  rfl

end Unification.OmegaNetworks.BatchDescent.Phase.Case
end

/-! # Controlling widths after an expansion of hosts -/

noncomputable section
namespace Unification.OmegaNetworks.BatchDescent.Phase.Case
open Assembly Coloring
variable {F : Type} [Field F] {b d : ℕ}
local notation "I" => Case F b d

structure Child (N : I → Template F) (δ : I → ℕ) : Prop where
  extent : ∀ i, (N i).scheme.h ≤ i.height
  allocation : ∀ i, (N i).scheme.m ≤ i.m + δ i
  growth : Short (fun i : I => 2 ^ δ i)
  single : ∀ i, (N i).scheme.k = 0
  spans : Short (fun i : I => 2 ^ (N i).scheme.e)
  neighbors : Short (fun i : I => 2 ^ (N i).scheme.d)
  bits : Short (fun i : I => (N i).scheme.ℓ)
  count : Short (fun i : I => (N i).count)

namespace Child

theorem parent : Child (fun i : I => i.T) (fun _ => 0) :=
  ⟨fun _ => le_rfl, fun _ => le_rfl, short_const 1, fun i : I => i.h.single,
    Case.spans.short, Case.slots.rate.short, Case.bits, counters⟩

theorem names : Long (fun i : I => i.S.e) :=
  ((long_const 3).mul world).mono (fun i : I => i.h.names)

variable {N : Case F b d → Template F} {δ f : Case F b d → ℕ} (H : Child N δ)
include H

theorem layer (h : Short f) : Row (fun i : I => 2 ^ (N i).scheme.h * f i) :=
  h.blocks.mono (fun i : I => Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) (H.extent i)))

theorem cost (h : Row f) : Cost (fun i : I => 2 ^ (N i).scheme.m * f i) :=
  (h.expand H.growth).mono
    (fun i : I => Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) (H.allocation i)))

theorem address : Long (fun i : I => (N i).scheme.m) :=
  (hosts.add H.growth.long.of_exp).mono H.allocation

theorem format : Cost (fun i : I => (N i).format.width) := by
  have top := Long.row (((H.neighbors.long.mul (H.address.add (long_const 2))).add (long_const 2)))
  have body := H.layer (H.bits.add H.count)
  refine (H.cost (top.add body)).mono fun i : I => ?_
  rw [Template.width]

theorem scheme : Cost (fun i : I => (N i).scheme.format.width) := by
  refine H.format.mono fun i : I => ?_
  rw [Format.width_pair]
  exact Nat.le_add_right ..

theorem row : Row (fun i : I => (Trail.rowFormat (N i).scheme i.S.h i.S.d i.S.e).width) := by
  have body := H.layer (H.spans.mul (lanes.rate.short.add levels.rate.short))
  have head : Row (fun i : I => i.S.d * i.S.e) := Long.row ((lanes.rate.short.long.mul names))
  refine (body.add head).mono fun i : I => ?_
  rw [Trail.width_row, H.single, add_zero, pow_add, mul_assoc]

theorem trail : Cost (fun i : I => (Trail.format (N i).scheme i.S.h i.S.d i.S.e).width) := by
  refine (H.cost H.row).mono fun i : I => ?_
  rw [Trail.width_format]

theorem full : Cost (fun i : I => (i.S.format (N i)).width) := by
  refine (H.format.add H.trail).mono fun i : I => ?_
  rw [Format.width_pair]

theorem sweep : Cost (fun i : I => Snapshot.sweepCost i.S (N i)) := by
  have tags := H.layer (((short_const 1).add H.bits).add H.bits)
  have address := Long.row (((long_const 4).mul (H.neighbors.long.mul H.address)))
  have aux : Cost (fun i : I => (Format.vec (N i).scheme.m (N i).header).width) := by
    refine H.format.mono fun i : I => ?_
    rw [Format.width_pair]
    exact Nat.le_add_left ..
  refine (((H.cost (address.add tags)).add (aux.scale 4)).add (H.trail.scale 4)).mono fun i : I => ?_
  rw [Snapshot.sweepCost, updateCost, Format.width_addr]

end Child
end Unification.OmegaNetworks.BatchDescent.Phase.Case
end

/-! # The cost of retaining exterior labels after an expansion -/

noncomputable section
namespace Unification.OmegaNetworks.BatchDescent.Phase.Case.Child
open Assembly Coloring
variable {F : Type} [Field F] {b d : ℕ}
local notation "I" => Case F b d
variable {N : Case F b d → Template F} {δ k : Case F b d → ℕ} (H : Child N δ)
  (hk : Short (fun i => 2 ^ k i))

private theorem old_height : Short (fun i : I => i.height) :=
  levels.rate.short.mono (fun i : I => i.h.height)

include H hk

theorem receipts :
    Cost (fun i : I => (Trail.receipts i.T.scheme (N i).scheme (k i) i.S.h i.S.d i.S.e).width) := by
  refine (H.cost (parent.row.left hk)).mono fun i : I => ?_
  rw [Format.width_vec, Format.width_vec]

theorem controls : Cost (fun i : I => (Trail.controls i.T.scheme (N i).scheme (k i)).width) := by
  have len := (((short_const 1).add hk.of_exp).add old_height).add parent.spans.of_exp
  refine (H.cost (H.layer (H.spans.mul len))).mono fun i : I => ?_
  rw [Trail.width_controls, H.single, i.h.single, add_zero, add_zero, pow_add, mul_assoc, mul_assoc]

private theorem execution : Cost (fun i : I => Trail.cost i.T.scheme (N i).scheme (k i) i.S.h i.S.d i.S.d i.S.e) := by
  let w := fun i : I => Trail.addressWidth i.T.scheme (N i).scheme (k i)
  let a := fun i : I => 1 + k i + i.T.scheme.e + (N i).scheme.e
  have wa (i : I) : w i ≤ i.height + a i := by
    unfold w Trail.addressWidth a
    rw [H.single, i.h.single]
    have := H.extent i
    unfold Case.height at *
    omega
  have ha : Short (fun i : I => 2 ^ a i) :=
    (((short_const (2 ^ 1)).exp_add hk).exp_add parent.spans).exp_add H.spans
  have hw : Short w := (old_height.add ha.of_exp).mono wa
  have hw' : Row (fun i : I => 2 ^ w i) := by
    refine ha.blocks.mono fun i : I => ?_
    rw [← pow_add]
    exact Nat.pow_le_pow_right (by decide) (wa i)
  have lane := (lanes (F := F) (b := b) (d := d)).rate.short
  have hs := (((((short_const 100).add hw).add (hk.mul (lane.add (short_const 1)))).add
    levels.rate.short).add lane).add lane
  exact H.cost ((hw'.mul (hs.pow 10)).add (Long.row (((Short.long hs).add names).pow 104)))

theorem carry {A : I → Format} (h : Cost (fun i : I => (A i).width)) :
    Cost (fun i : I => Trail.carryCost i.T.scheme (N i).scheme (k i)
      i.S.h i.S.d i.S.d i.S.e (A i) (N i).format) := by
  have feed := (H.receipts hk).add (H.controls hk)
  refine (((h.scale 20).add ((H.format.add feed).scale 16)).add ((execution H hk).scale 4)).mono fun i : I => ?_
  rw [Trail.carryCost, show (Trail.feed _ _ _ _ _ _).width = _ from Format.width_pair ..]

end Unification.OmegaNetworks.BatchDescent.Phase.Case.Child
end

/-! # Gathering neighboring records without duplicating long addresses per block -/

noncomputable section
namespace Unification.OmegaNetworks.BatchDescent.Phase.Case.Child
open Assembly Coloring
variable {F : Type} [Field F] {b d : ℕ}
local notation "I" => Case F b d

theorem current : Cost (fun i : I => (Trail.source i.T.scheme i.S.h i.S.d i.S.e).width) := by
  refine (parent.scheme.add parent.trail).mono fun i : I => ?_
  rw [Format.width_pair]

private theorem bank : Cost (fun i : I => (Trail.bank i.T.scheme i.S.h i.S.d i.S.e).width) := by
  have h : Long (fun i : I => 2 ^ i.T.scheme.d * i.m) := parent.neighbors.long.mul hosts
  refine (Row.hosts (h.row.add parent.row)).mono fun i : I => ?_
  rw [Format.width_vec, Format.width_pair, Format.width_vec, Format.width_addr]

theorem fan : Short (fun i : I => 2 ^ (i.T.scheme.d + 1)) :=
  parent.neighbors.exp_add (short_const (2 ^ 1))

theorem gather {N : I → Template F} {δ c : I → ℕ} (H : Child N δ)
    (h : Cost (fun i : I => gatherCost i.m i.T.scheme.d (Trail.rowFormat i.T.scheme i.S.h i.S.d i.S.e).width (c i))) :
    Cost (fun i : I => Trail.gatherBound i.T.scheme (N i).scheme i.S.h i.S.d i.S.e
      (Trail.rowFormat i.T.scheme i.S.h i.S.d i.S.e).width (c i)) := by
  have extra := ((current.add bank).add (parent.receipts parent.neighbors)).add (H.receipts fan)
  exact h.add (extra.scale 64)

end Unification.OmegaNetworks.BatchDescent.Phase.Case.Child
end

/-! # A common description for all branches of one wire-saving step -/

noncomputable section
namespace Unification.OmegaNetworks.BatchDescent.Beat
open Packing Assembly Assembly.History
open scoped Classical
variable {F : Type} [Field F] {x y : Wire} (P : Gadget F)
  (S : Setup F x y) (T : Template F) (z : ℕ) (hz : 0 < z) (Δ : ℕ) (R : Budget) (a : ℕ)

def k := Nat.clog 2 (256 * (coreBins Δ + 1))
def b := Nat.clog 2 (Fintype.card (Branches.Tag P))
def gain := 10 * (4 * Δ) ^ 300 * 2 ^ (k Δ)
def e := Nat.clog 2 (gain Δ * R.load)
def c := Nat.clog 2 (2 ^ S.discount * (gain Δ * R.load) * S.U + 1)

abbrev meter := Template.Meter.bounded (c S Δ R) 1 (1 / (2 : ℝ) ^ S.discount)
abbrev book := Book.make T.scheme P z hz T.order {S.U}
abbrev cap := (book P S T z hz).overhead (e Δ R) + R.tag * (2 ^ S.discount * (gain Δ * R.load))
abbrev next := T.after a Δ (degreeBound S T Δ) (book P S T z hz) (e Δ R)
  (cap P S T z hz Δ R) (meter S Δ R)
abbrev added := (Post.headerFmt (T.degree a Δ (degreeBound S T Δ)) (e Δ R)
  (book P S T z hz).d).width + (book P S T z hz).overhead (e Δ R)

theorem choices : Fintype.card (Branches.Tag P) ≤ 2 ^ (b P) := Nat.le_pow_clog (by decide) _

theorem bins : 256 * (coreBins Δ + 1) ≤ 2 ^ (k Δ) := Nat.le_pow_clog (by decide) _

theorem positive : 1 ≤ k Δ := by
  have := bins Δ
  by_contra! h
  rw [show k Δ = 0 by omega, pow_zero] at this
  omega

omit [Field F] in
theorem degree_le : Δ ≤ degreeBound S T Δ :=
  (Nat.le_add_right _ _).trans (Nat.le_add_right _ _)

end Unification.OmegaNetworks.BatchDescent.Beat
end

/-! # Format widths and hardware costs for one batch step -/

noncomputable section
namespace Unification.OmegaNetworks.BatchDescent.Beat
open Packing Assembly Coloring
variable {F : Type} [Field F] {x y : Wire} (P : Gadget F)
  (S : Setup F x y) (T : Template F) (z : ℕ) (hz : 0 < z) (Δ : ℕ) (R : Budget) (r : ℕ)

local notation "a" => (T.scheme.h - r)
local notation "n" => (T.scheme.h - a)
local notation "C" => degreeBound S T Δ
local notation "m" => T.scheme.m
local notation "d" => T.scheme.d
local notation "q" => ((d + 1) * n)
local notation "Y" => next P S T z hz Δ R a
local notation "M" => book P S T z hz
local notation "𝓔" => e Δ R
local notation "𝓒" => cap P S T z hz Δ R
local notation "𝓚" => meter S Δ R

abbrev In := (S.format T).pair (T.Candidate a (b P))
abbrev Saved := Trail.source T.scheme S.h S.d S.e
abbrev Mid := (T.Headed a (b P) Δ C).pair (Saved S T)

def accessCost (j v : ℕ) := 1000000 * 2 ^ j * (j + v + 1)
def parcel := (Group.Parcel d a n T.count).width
def labels := (Window.LabelSet a n).width
def walk := 2 ^ a * (Window.Walks 8 d (T.WithCount a (b P))).width
def origin := (Trail.rowFormat T.scheme S.h S.d S.e).width
def precision := T.size a + 2 ^ (Window.Tile.radius d + (n + 1)) + 2 ^ (T.degree a Δ C)
def profile := 2 ^ (b P) + 4 * P.b

def prepareCost := T.prepareCost a (b P) (parcel T r) (accessCost (m + q) (parcel T r))
  (labels T r) (accessCost (m + d) (labels T r))
def headedCost := T.headedCost a (b P) Δ C (profile P)
def issueCost := T.issueCost a (b P) Δ C M 𝓔 𝓒 𝓚 (T.Pointers 𝓔)
  (walk P T r) (accessCost (m + d) (walk P T r)) (precision S T Δ r)

def markWidth := (T.PollRow a (b P)).width + (Side.Input (n + T.scheme.e) (b P)).width
def issueWidth := T.issueWidth a (b P) Δ C M 𝓔 𝓒 𝓚 (T.Pointers 𝓔)
def arity := T.arity a (b P) + markWidth P T r + issueWidth P S T z hz Δ R r + 2 * (Y).scheme.ℓ

def firstCost := 100 * (In P S T r).width + prepareCost P T r + headedCost P S T Δ r
def secondCost := 100 * (Mid P S T Δ r).width + issueCost P S T z hz Δ R r +
  Trail.gatherBound T.scheme (Y).scheme S.h S.d S.e (origin S T) (accessCost (m + d) (origin S T)) +
  Trail.carryCost T.scheme (Y).scheme (d + 1) S.h S.d S.d S.e (Mid P S T Δ r) (Y).format
def totalCost := firstCost P S T Δ r + secondCost P S T z hz Δ R r +
  4 * (T.Candidate a (b P)).width + Snapshot.sweepCost S Y

end Unification.OmegaNetworks.BatchDescent.Beat
end

/-! # Numerical bounds for exchanges with dynamically addressed neighbors -/

noncomputable section
namespace Unification.OmegaNetworks.BatchDescent.Beat
open Assembly Packing Phase Phase.Case

variable {F : Type} [Field F] (b d : ℕ)
  {j v : Case F b d → ℕ} (hj : Short (fun i => 2 ^ (j i))) (hv : Case.Row v)
local notation "I" => Case F b d

include hj hv

private theorem packet_bound : Cost (fun i : I => 2 ^ (i.m + j i) * (i.m + j i + v i + 1)) :=
  Row.expand (((Long.row (hosts.add hj.long.of_exp)).add hv).add (long_const 1).row) hj

theorem access_bound : Cost (fun i : I => accessCost (i.m + j i) (v i)) := by
  refine ((packet_bound b d hj hv).scale 1000000).mono fun i => ?_
  rw [accessCost, mul_assoc]

theorem gather_bound : Cost (fun i : I => gatherCost i.m (j i) (v i) (accessCost (i.m + j i) (v i))) := by
  have hi : Long (fun i : I => (100 + (i.m + j i + 3 * i.m + 1)) ^ 200) :=
    ((long_const 100).add (((hosts.add hj.long.of_exp).add ((long_const 3).mul hosts)).add (long_const 1))).pow _
  refine ((((access_bound b d hj hv).scale 4).add ((hi.row.expand hj).scale 4)).add
    ((packet_bound b d hj hv).scale 1100)).mono fun i => ?_
  rw [gatherCost, mul_assoc 1100]

theorem read_bound : Cost (fun i : I => Window.readCost i.m (j i) (v i) (accessCost (i.m + j i) (v i))) :=
  (gather_bound b d hj hv).add ((Row.hosts (((hosts.row.add hv).left hj).add hv)).scale 1000)

end Unification.OmegaNetworks.BatchDescent.Beat
end

/-! # Electing the common layout and matching in an encoded batch -/

noncomputable section
namespace Unification.OmegaNetworks.BatchDescent.Beat
open Packing Assembly
open scoped Classical

variable {F : Type} [Field F] {x y : Wire} {P : Gadget F}
  {S : Setup F x y} {T : Template F} {z Δ : ℕ} {R : Budget} {w r d K : ℕ} {σ : ℝ}
  (h : Phase.Input S T R w r P.b (P.b * z) z d K σ)

local notation "a" => (T.scheme.h - r)
local notation "C" => degreeBound S T Δ
local notation "cost" => ((R.load : ℝ) * S.z)

include h in
theorem scale_le : S.z ≤ z := Nat.le_of_dvd h.vpos h.divides

include h in
theorem reserve : 0 < S.U := (Nat.mul_pos P.pos h.vpos).trans_le h.ceiling

include h in
theorem slack_pos : 0 ≤ σ :=
  nonneg_of_mul_nonneg_left (le_trans (by positivity) h.slack) (by positivity)

include h in
theorem enough (hK : 2 ^ (k Δ) ≤ K) : k Δ ≤ T.scheme.h - a := by
  rw [Nat.sub_sub_self h.group]
  exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp (hK.trans h.room)

include h in
theorem slack (hK : 2 ^ (k Δ) ≤ K) (v : ℕ) (hv : v ≤ 2 ^ T.scheme.m) :
    (2 : ℝ) ^ (k Δ) * cost * (v * 2 ^ a : ℕ) ≤ σ := by
  apply le_of_mul_le_mul_right _ (show (0 : ℝ) < 2 ^ r by positivity)
  apply le_trans _ h.slack
  push_cast
  rw [mul_assoc, mul_assoc (v : ℝ), ← pow_add, Nat.sub_add_cancel h.group, pow_add]
  gcongr
  · exact_mod_cast hK
  · exact_mod_cast hv

include h in
theorem delayed : T.scheme.h - a ≤ 32 * Nat.clog 2 (2 * C) := by
  have hh : 2 ^ S.h ≤ 2 * C := by
    unfold degreeBound
    have := Nat.two_pow_pos T.scheme.m
    have := Nat.two_pow_pos S.h
    omega
  have ht := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
    (hh.trans (Nat.le_pow_clog (by decide : 1 < 2) _))
  have := h.height
  omega

variable (q : (frame S T (P.b * z) Δ R).state)

abbrev Poll := T.Selection a (Nat.sub_le _ _) (b P) (k Δ) cost Δ C q.val.encodes σ
  (Nat.mul_pos P.pos h.vpos)

theorem elect (hd : 0 < Δ) (hk : 2 ^ (k Δ) ≤ K) : Nonempty (Poll h q) := by
  have hv : Fintype.card q.val.G.V ≤ 2 ^ T.scheme.m := by
    simpa using Fintype.card_le_of_injective _ q.val.encodes.post.host.injective
  have hl : 0 < cost := by exact_mod_cast (Nat.mul_pos P.pos h.vpos).trans_le h.load
  exact T.selection a (Nat.sub_le _ _) (b P) (k Δ) cost Δ C q.val.encodes σ _
    hd (hd.trans_le (degree_le S T Δ)) (positive Δ) (enough h hk) hl q.property.bounded
    (bins Δ) (slack h hk _ hv) (fun _ => delayed h)

abbrev Ticket := T.Branch P a (Nat.sub_le _ _) (b P) (k Δ) cost Δ C z σ (Nat.mul_pos P.pos h.vpos)

def ticket (s : Poll h q) (i : s.choices) : Ticket (Δ := Δ) h where
  T := Stack.Outer S.input S.output
  x := S.input
  y := S.output
  L := S.fringe
  G := q.val.G
  r := q.val.rows
  p := q.val.encodes
  s := s
  i := i
  v := ((Classical.choice q.property.live, 0), ⟨0, 0⟩)

end Unification.OmegaNetworks.BatchDescent.Beat
end

/-! # Validation and permutation ranges for a batch of wire-saving gadgets -/

noncomputable section
namespace Unification.OmegaNetworks.BatchDescent.Beat
open Packing Assembly Coloring
open scoped Classical

variable {F : Type} [Field F] {x y : Wire} {P : Gadget F}
  {S : Setup F x y} {T : Template F} {z Δ : ℕ} {R : Budget} {w r d K : ℕ} {σ : ℝ}
  (h : Phase.Input S T R w r P.b (P.b * z) z d K σ)

local notation "a" => (T.scheme.h - r)
local notation "C" => degreeBound S T Δ
local notation "Y" => next P S T z h.vpos Δ R a
local notation "n" => (T.scheme.h - a)
local notation "j" => (T.scheme.m + T.scheme.d)
local notation "q" => (T.scheme.m + (T.scheme.d + 1) * n)
local notation "cost" => ((R.load : ℝ) * S.z)

def scale (Δ : ℕ) := 3 + arity P S T z h.vpos Δ R r + 2 * 2 ^ (2 * w) * (4 * w)

def tables (Δ : ℕ) (gate : Table F) :=
  insert gate (insert (Snapshot.sweepTable (next P S T z h.vpos Δ R a))
    (insert (T.markTable a (b P)) (T.keys a (b P) (k Δ) cost Δ (degreeBound S T Δ))))

abbrev allowed (Δ : ℕ) (gate : Table F) := Allowed F w ∪ (tables h Δ gate : Set (Table F))

theorem three : 3 ≤ scale h Δ := (Nat.le_add_right ..).trans (Nat.le_add_right ..)

theorem fits : arity P S T z h.vpos Δ R r ≤ scale h Δ :=
  (Nat.le_add_left ..).trans (Nat.le_add_right ..)

variable (gate : Table F) (hk : 2 ^ (k Δ) ≤ K) (hd : d + 1 ≤ K)

include hk hd in
theorem access (v : ℕ) : Access F (scale h Δ) (allowed h Δ gate) j v (accessCost j v) ∧
    Access F (scale h Δ) (allowed h Δ gate) q v (accessCost q v) := by
  have hh : q ≤ 2 * w := by
    refine le_trans ?_ h.upper
    exact Nat.add_le_add_left (Nat.mul_le_mul ((Nat.add_le_add_right h.degree 1).trans hd)
      ((Nat.sub_le ..).trans (h.height.trans (Nat.le_add_right ..)))) _
  have hpos := (positive Δ).trans (enough h hk)
  have hj : j ≤ q := Nat.add_le_add_left
    ((Nat.le_succ _).trans (Nat.le_mul_of_pos_right _ hpos)) _
  have hw : 0 < w := by
    have hq : 0 < q := Nat.lt_of_lt_of_le (Nat.mul_pos (by omega) hpos) (Nat.le_add_left ..)
    omega
  have read (i : ℕ) (hl : w ≤ i) (hr : i ≤ 2 * w) :
      Access F (scale h Δ) (allowed h Δ gate) i v (accessCost i v) := by
    have size : 2 * 2 ^ i * (4 * w) ≤ scale h Δ := by
      refine le_trans ?_ (Nat.le_add_left ..)
      exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) hr))
    exact (exchange F v hw hl hr size).widen le_rfl (fun _ ht => Or.inl (sort_allowed ht))
  exact ⟨read _ (h.lower.trans (Nat.le_add_right ..)) (hj.trans hh), read _ (h.lower.trans (Nat.le_add_right ..)) hh⟩

variable (s : ∀ t : (frame S T (P.b * z) Δ R).state, Poll h t)

def start (i : (frame S T (P.b * z) Δ R).state) (l : (T.Candidate a (b P)).obj) : (Mid P S T Δ r).obj :=
  T.start P a (Nat.sub_le ..) (b P) (k Δ) cost Δ C (Trail.format T.scheme S.h S.d S.e) (i.val.code, l)

include hk hd in
theorem first : Computes F (scale h Δ) (allowed h Δ gate) (In P S T r) (Mid P S T Δ r)
    (fun t : (frame S T (P.b * z) Δ R).state × (T.Candidate a (b P)).obj => (t.1.val.code, t.2))
    (fun t => start (P := P) (r := r) t.1 t.2)
    (fun t => if (((s t.1).selector (choices P)).read t.2).isSome then 1 else 0)
    (firstCost P S T Δ r) := by
  have fit := fits (Δ := Δ) h
  unfold arity at fit
  let X (t : (frame S T (P.b * z) Δ R).state × (T.Candidate a (b P)).obj) : (In P S T r).obj :=
    (t.1.val.code, t.2)
  have allow : (T.keys a (b P) (k Δ) cost Δ C : Set _) ⊆ allowed h Δ gate :=
    fun _ ht => Or.inr (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem ht)))
  have ar : markWidth P T r ≤ scale h Δ := by omega
  have hp : 4 * P.b ≤ 2 ^ (profile P) := (Nat.le_add_left ..).trans (Nat.lt_two_pow_self.le)
  have all := T.start_net P a (Nat.sub_le ..) (b P) (k Δ) cost Δ C (Trail.format T.scheme S.h S.d S.e)
    (three h) ((positive Δ).trans (enough h hk)) (access h gate hk hd (parcel T r)).2 le_rfl
    (access h gate hk hd (labels T r)).1 le_rfl (by omega) allow ar
    (Or.inr (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_self ..))))
    (profile P) (Nat.le_add_right ..) hp X (fun t => t.1.val.encodes.reciprocal)
  obtain ⟨f, hf, he⟩ := all
  refine ⟨f, hf, fun t v => ?_⟩
  refine (he t v).trans ?_
  have hw := (s t.1).valid_eq (choices P) t.2
  change (if start (P := P) (r := r) t.1 t.2 = v then T.valid a (b P) P
    (T.prepared a (Nat.sub_le ..) (b P) (k Δ) cost Δ C (t.1.val.rows, t.2)) else 0) = _
  rw [hw]
  dsimp only
  cases ((s t.1).selector (choices P)).read t.2 <;> rfl

end Unification.OmegaNetworks.BatchDescent.Beat
end

/-! # Polynomial description lengths for one wire-saving step -/

noncomputable section
namespace Unification.OmegaNetworks.BatchDescent.Beat
open Assembly History Packing Phase Phase.Case Coloring
open scoped Classical

variable {F : Type} [Field F] (P : Gadget F) (Δ d : ℕ)
local notation "I" => Case F P.b d

private theorem log_bound (x y z : ℕ) (h : z ≤ (x + 1) * (1 + y)) :
    Nat.clog 2 z ≤ x + Nat.clog 2 (1 + y) := by
  apply (Nat.clog_le_iff_le_pow (by decide)).mpr
  rw [pow_add]
  exact h.trans (Nat.mul_le_mul Nat.lt_two_pow_self (Nat.le_pow_clog (by decide) _))

theorem spans_bound : Base (fun i : I => 2 ^ e Δ i.R) :=
  ((base_const (gain Δ)).mul load).exp_clog

theorem history_factor : Base (fun i : I => 2 ^ i.S.discount * (gain Δ * i.R.load)) :=
  discount.mul ((base_const (gain Δ)).mul load)

theorem meter_bound : Base (fun i : I => (meter i.S Δ i.R).count) := by
  refine (base_const 3).mul (((history_factor P Δ d).add Case.units).mono fun i => ?_)
  exact log_bound _ _ _ (by simp only [add_mul, mul_add, one_mul, mul_one]; omega)

def maxDegree := (d + Nat.clog 2 ((4 * Δ) ^ 300) + 1) * 3

theorem child_degree (i : I) :
    i.T.degree i.a Δ (degreeBound i.S i.T Δ) ≤ maxDegree Δ d := by
  simp only [Template.degree, Template.bound, i.h.core, Bool.false_eq_true, ↓reduceIte]
  exact Nat.mul_le_mul_right 3 (Nat.add_le_add_right (Nat.add_le_add i.h.degree (min_le_right ..)) 1)

theorem child_slots : Base (fun i : I => 2 ^ i.T.degree i.a Δ (degreeBound i.S i.T Δ)) :=
  (base_const (2 ^ maxDegree Δ d)).mono fun i => Nat.pow_le_pow_right (by decide) (child_degree P Δ d i)

private theorem role_bound : Rate (fun i : I => Kind.width i.T.scheme P (i.T.scheme.e + 2)) := by
  have h : Rate (fun i : I => 1 + (Fintype.card (Role P) + 2 ^ (i.T.scheme.e + 2))) :=
    (rate_const 1).add ((rate_const _).add (spans.exp_add (rate_const (2 ^ 2))))
  refine ((h.add (rate_const 1)).clog).mono fun i => ?_
  simp only [Kind.width, Kind.Small, Fintype.card_sum, Fintype.card_fin, Dense.used, i.h.single, pow_zero]
  rfl

theorem overhead_bound : Rate (fun i : I => (book P i.S i.T i.v i.h.vpos).overhead (e Δ i.R)) := by
  have he := (spans_bound P Δ d).rate
  have hs : Rate (fun i : I => 2 ^ (book P i.S i.T i.v i.h.vpos).s) :=
    (spans.exp_add (rate_const (2 ^ 2))).exp_add (rate_const (2 ^ Nat.clog 2 (P.b + 1)))
  have hd : Rate (fun i : I => (book P i.S i.T i.v i.h.vpos).d) := by
    simpa only [book, Book.make, Book.lenBits, Finset.card_singleton] using
      (rate_const (Nat.clog 2 (1 + 3)) : Rate (fun _ : I => _))
  have hr := role_bound P d
  have hl : Rate (fun i : I => Dense.used (i.T.scheme.ℓ + Kind.width i.T.scheme P (i.T.scheme.e + 2))) :=
    (hr.add lengths).mono fun i => log_bound _ _ _ (by simp only [add_mul, mul_add, one_mul, mul_one]; omega)
  have hw := (he.mul hd).add (he.mul ((rate_const 1).add
    ((rate_const 0).add (hs.mul ((rate_const 1).add (he.of_exp.add hd))))))
  refine ((hw.add (he.mul hl)).add (he.mul hr)).mono fun i => ?_
  rw [Book.overhead, Post.bookkeeping, Dense.overhead, width_code]

theorem added_bound : Rate (fun i : I => added P i.S i.T i.v i.h.vpos Δ i.R i.a) := by
  have he := (spans_bound P Δ d).rate
  have hq := (child_slots P Δ d).rate.of_exp
  have hd : Rate (fun i : I => (book P i.S i.T i.v i.h.vpos).d) := by
    simpa only [book, Book.make, Book.lenBits, Finset.card_singleton] using
      (rate_const (Nat.clog 2 (1 + 3)) : Rate (fun _ : I => _))
  have h := (rate_const 1).add (he.mul (hd.add ((rate_const 1).add ((rate_const 1).add (hq.add he.of_exp)))))
  refine (h.add (overhead_bound P Δ d)).mono fun i => ?_
  simp only [added, Post.headerFmt, Post.field, Format.width_pair, Format.width_vec, Format.width_addr]
  rw [Format.width_bit]

theorem bits_bound : ∃ k : ℕ, ∀ i : I,
    (next P i.S i.T i.v i.h.vpos Δ i.R i.a).scheme.ℓ ≤ (1 + i.R.tag) * i.rate ^ k := by
  obtain ⟨k, h⟩ := ((added_bound P Δ d).add (history_factor P Δ d).rate).bound
  refine ⟨k, fun i => ?_⟩
  let t := added P i.S i.T i.v i.h.vpos Δ i.R i.a
  let f := 2 ^ i.S.discount * (gain Δ * i.R.load)
  calc
    _ = t + i.R.tag * f := by
      change (Post.record _ _ _ (.addr _)).width = _
      simp only [t, f, added, cap, Post.record, Post.headerFmt, Format.width_pair, Format.width_addr, add_assoc]
    _ ≤ (1 + i.R.tag) * (t + f) := by simp only [add_mul, mul_add, one_mul]; omega
    _ ≤ _ := Nat.mul_le_mul_left _ (h i)

theorem next_bits : Short (fun i : I => (next P i.S i.T i.v i.h.vpos Δ i.R i.a).scheme.ℓ) := by
  obtain ⟨k, h⟩ := bits_bound P Δ d
  exact (((short_const 1).add tags).mul ((Poly.of_le short_two rate_short).pow k)).mono h

end Unification.OmegaNetworks.BatchDescent.Beat
end

/-! # Widths of the local lookup tables -/

noncomputable section
namespace Unification.OmegaNetworks.BatchDescent.Beat
open Assembly History Packing Phase Phase.Case Coloring Window

variable {F : Type} [Field F] (P : Gadget F) (Δ d : ℕ)
local notation "I" => Case F P.b d

theorem child_factor : Short (fun i : I => 2 ^ (i.n + 1)) :=
  tiles.rate.short.exp_add (short_const (2 ^ 1))

theorem seat_factor : Short (fun i : I => 2 ^ (i.n + i.T.scheme.e)) :=
  tiles.rate.short.exp_add spans.short

theorem radius_factor : Short (fun i : I => 2 ^ (Tile.radius i.T.scheme.d)) :=
  (short_const (2 ^ (Tile.radius d))).mono fun i =>
    Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_right _ (Nat.add_le_add_right i.h.degree 1))

theorem mask_factor : Short (fun i : I => 2 ^ (Tile.radius i.T.scheme.d + (i.n + 1))) :=
  (radius_factor P d).exp_add (child_factor P d)

theorem source_bound : Short (fun i : I => (i.T.Source i.a (b P)).width) := by
  have hn : Short (fun i : I => 2 ^ i.n) := tiles.rate.short
  have he : Short (fun i : I => 2 ^ i.T.scheme.e) := spans.short
  have hd : Short (fun i : I => 2 ^ i.T.scheme.d) := Case.slots.rate.short
  have hw := (child_factor P d).of_exp
  have occ := hw.add (he.mul ((short_const 1).add (hd.of_exp.add he.of_exp)))
  have mat := (hn.mul (short_const 1)).add ((hn.mul occ).add (hn.mul (hd.mul hw)))
  refine ((hn.mul Case.bits).add (((seat_factor P d).mul (short_const (b P))).add mat)).mono fun i => ?_
  simp only [Template.Source, Window.Source, Match.Input, Format.width_pair, Format.width_vec, Format.width_addr]
  rw [Format.width_bit, Format.width_addr (i.T.scheme.h - i.a + 1)]

theorem count_bound : Short (fun i : I => (i.T.WithCount i.a (b P)).width) := by
  refine ((source_bound P d).add (tiles.rate.short.mul counters)).mono fun i => ?_
  rw [Template.WithCount, Format.width_pair, Format.width_vec, Format.width_addr]

theorem pollRow_bound : Short (fun i : I => (i.T.PollRow i.a (b P)).width) := by
  refine ((short_const 1).add (source_bound P d)).mono fun i => ?_
  rw [Template.PollRow, Format.width_pair, Format.width_bit]

theorem side_bound : Short (fun i : I => (Side.Input (i.n + i.T.scheme.e) (b P)).width) := by
  refine ((seat_factor P d).mul (short_const (Side.Entry (b P)).width)).mono fun i => ?_
  rw [Side.Input, Format.width_vec]

theorem markWidth_bound : Short (fun i : I => markWidth P i.T i.r) :=
  (pollRow_bound P d).add (side_bound P d)

theorem pointers_bound : Short (fun i : I => (i.T.Pointers (e Δ i.R)).width) := by
  have hh : Short (fun i : I => i.height) := levels.rate.short.mono fun i => i.h.height
  have hd : Short (fun i : I => i.T.scheme.d + 1) := Case.slots.rate.short.of_exp.add (short_const 1)
  have hp := (short_const 1).add (hd.add (hh.add ((short_const 0).add spans.short.of_exp)))
  refine ((spans_bound P Δ d).rate.short.mul hp).mono fun i => ?_
  simp only [Template.Pointers, Trail.pointer, Format.width_pair, Format.width_vec, Format.width_addr, pow_zero, one_mul]
  rw [i.h.single, Format.width_bit, Format.width_addr (i.T.scheme.d + 1)]

theorem label_bound : Short (fun i : I => (i.T.Label i.a Δ (degreeBound i.S i.T Δ)
    (book P i.S i.T i.v i.h.vpos) (e Δ i.R) (cap P i.S i.T i.v i.h.vpos Δ i.R)
    (meter i.S Δ i.R) (i.T.Pointers (e Δ i.R))).width) := by
  refine ((next_bits P Δ d).add ((meter_bound P Δ d).rate.short.add (pointers_bound P Δ d))).mono fun i => ?_
  rw [Template.Label, Format.width_pair, Format.width_pair, Format.width_addr, Format.width_addr]

theorem mask_bound : Short (fun i : I => (Tile.mask i.T.scheme.d i.n
    (i.T.degree i.a Δ (degreeBound i.S i.T Δ))).width) := by
  have h := mask_factor P d
  refine (h.mul ((child_slots P Δ d).rate.short.mul h)).mono fun i => ?_
  simp only [Tile.mask, Format.width_vec]
  rw [Format.width_bit, mul_one]

theorem word_bound : Short (fun i : I => (Tile.word i.T.scheme.d i.a i.n
    (i.T.degree i.a Δ (degreeBound i.S i.T Δ)) (i.T.WithCount i.a (b P))).width) := by
  have h := mask_factor P d
  have hw := (short_const 2).add (groups.rate.short : Short (fun i : I => i.a))
  refine (((hw.add (child_factor P d).of_exp).add (h.mul ((child_slots P Δ d).rate.short.mul h))).add
    ((radius_factor P d).mul (count_bound P d))).mono fun i => ?_
  rw [Tile.width]

theorem issueWidth_bound : Short (fun i : I => issueWidth P i.S i.T i.v i.h.vpos Δ i.R i.r) :=
  (word_bound P Δ d).add (label_bound P Δ d)

end Unification.OmegaNetworks.BatchDescent.Beat
end

/-! # The next frame of a contraction satisfies the host and block bounds -/

noncomputable section
namespace Unification.OmegaNetworks.BatchDescent.Beat
open Packing Phase Phase.Case
variable {F : Type} [Field F] (P : Gadget F) (Δ d : ℕ)
local notation "I" => Case F P.b d

theorem child_bound : Child (fun i : I => next P i.S i.T i.v i.h.vpos Δ i.R i.a)
    (fun i => i.n + 1) :=
  ⟨fun _ => Nat.sub_le .., fun _ => le_rfl, child_factor P d, fun _ => rfl,
    (spans_bound P Δ d).rate.short, (child_slots P Δ d).rate.short,
    next_bits P Δ d, (meter_bound P Δ d).rate.short⟩

end Unification.OmegaNetworks.BatchDescent.Beat
end

/-! # Arity of a grouping and voting table -/

noncomputable section
namespace Unification.OmegaNetworks.BatchDescent.Beat

open Assembly Packing Phase Phase.Case Coloring

variable {F : Type} [Field F] (P : Gadget F) (d : ℕ)
local notation "I" => Case F P.b d

theorem path_factor : Short (fun i : I => 2 ^ ((i.T.scheme.d + 1) * i.n)) := by
  have h : Short (fun i : I => 2 ^ i.n) := tiles.rate.short
  refine (h.pow (d + 1)).mono fun i => ?_
  rw [← pow_mul, mul_comm i.n]
  exact Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_right _ (Nat.succ_le_succ i.h.degree))

theorem tableWidth_bound : Short (fun i : I => i.T.tableWidth) := by
  have he : Short (fun i : I => 2 ^ i.T.scheme.e) := spans.short
  have hd : Short (fun i : I => i.T.scheme.d) := Case.slots.rate.short.of_exp
  refine (Case.bits.add (he.mul ((short_const 1).add (hd.add he.of_exp)))).mono fun i => ?_
  simp only [Template.tableWidth, Window.Outgoing, Format.width_vec, Format.width_pair, Format.width_addr]
  rw [Format.width_bit]

theorem patch_bound : Short (fun i : I => (Group.Patch ((i.T.scheme.d + 1) * i.n) i.n i.T.count).width) := by
  have hp := path_factor P d
  refine ((short_const 1).add (hp.mul ((hp.mul (short_const 2)).add
    (tiles.rate.short.mul counters)))).mono fun i => ?_
  rw [Group.width_patch]

theorem groupLabels_bound : Short (fun i : I => (Group.Labels i.n).width) := by
  refine (tiles.rate.short.mul (child_factor P d).of_exp).mono fun i => ?_
  rw [Group.Labels, Format.width_vec, Format.width_addr]

theorem groupArity_bound : Short (fun i : I => Group.arity ((i.T.scheme.d + 1) * i.n) i.n i.T.count) := by
  have ht : Short (fun i : I => 2 ^ i.n) := tiles.rate.short
  have hw := (child_factor P d).of_exp
  have hs : Short (fun i : I => (Group.Summary i.n).width) :=
    (ht.mul (ht.of_exp.add (ht.mul hw))).mono fun i => by rw [Group.width_summary]
  exact (((patch_bound P d).add hs).add ht.of_exp).add (groupLabels_bound P d)

theorem colors_bound : Short (fun i : I => (i.T.Colors i.a).width) := by
  refine tiles.rate.short.mono fun i => ?_
  rw [Template.Colors, Format.width_vec, Format.width_bit, mul_one]

theorem vote_bound : Short (fun i : I => (i.T.Vote i.a).width) := by
  refine ((child_factor P d).mul ((seat_factor P d).of_exp.add (short_const 1))).mono fun i => ?_
  rw [Template.Vote, Format.width_vec, Format.width_addr]

theorem prepareWidth_bound : Short (fun i : I => i.T.arity i.a (b P)) :=
  (((tableWidth_bound P d).add (groupArity_bound P d)).add
    ((child_factor P d).of_exp.add (colors_bound P d))).add ((pollRow_bound P d).add (vote_bound P d))

end Unification.OmegaNetworks.BatchDescent.Beat
end

/-! # Common graph widths and charge per occupied block -/

noncomputable section
namespace Unification.OmegaNetworks.BatchDescent.Beat
open Assembly History Packing Phase Phase.Case Coloring Window

variable {F : Type} [Field F] (P : Gadget F) (Δ d : ℕ)
local notation "I" => Case F P.b d

theorem size_bound : Long (fun i : I => i.T.size i.a) :=
  hosts.add (child_factor P d).long.of_exp

theorem expanded {f : I → ℕ} (h : Case.Row f) : Cost (fun i : I => 2 ^ (i.T.size i.a) * f i) :=
  h.expand (child_factor P d)

theorem format_bound : Cost (fun i : I => i.T.format.width) := Case.Child.parent.format

theorem next_bound : Cost (fun i : I => (next P i.S i.T i.v i.h.vpos Δ i.R i.a).format.width) :=
  (child_bound P Δ d).format

theorem grouped {A : I → Format} (h : Short (fun i => (A i).width)) :
    Cost (fun i : I => (Fmt.groups i.m i.T.scheme.d i.a (A i)).width) := by
  have hc : Long (fun i : I => 2 ^ i.T.scheme.d * i.m) := Case.slots.rate.short.long.mul hosts
  refine (Row.hosts (hc.row.add h.groups)).mono fun i => ?_
  exact le_of_eq (Fmt.width_rows _ _ _ _)

theorem counted_bound : Cost (fun i : I => (i.T.Counted i.a (b P)).width) :=
  grouped P d (count_bound P d)

theorem poll_bound : Cost (fun i : I => (i.T.Poll i.a (b P)).width) := by
  refine ((format_bound P d).add (grouped P d (source_bound P d))).mono fun i => ?_
  rw [Template.Poll, Format.width_pair]

theorem seats_bound : Cost (fun i : I => Fintype.card (i.T.Slots i.a)) := by
  refine (seat_factor P d).groups.hosts.mono fun i => ?_
  rw [Fintype.card_congr (i.T.seatIndex i.a).symm, Fintype.card_fin, pow_add, pow_add, mul_assoc]

theorem candidate_bound : Cost (fun i : I => (i.T.Candidate i.a (b P)).width) := by
  refine ((seats_bound P d).mul (short_const (b P))).mono fun i => ?_
  simp only [Template.Candidate, Branches.format, Fmt.width_pi, Format.width_addr, Finset.sum_const,
    Finset.card_univ, smul_eq_mul]
  rfl

theorem status_bound : Cost (fun i : I => (i.T.Status i.a).width) := by
  refine (expanded P d (long_const 1).row).mono fun i => ?_
  rw [Template.Status, Format.width_vec, Format.width_bit]

theorem graph_bound : Cost (fun i : I => (i.T.Graph i.a Δ (degreeBound i.S i.T Δ)).width) := by
  have h := (child_slots P Δ d).rate.short.long.mul (size_bound P d)
  refine (expanded P d (Long.row h)).mono fun i => ?_
  rw [Template.Graph, Neighborhood.Rows, Format.width_vec, Format.width_vec, Format.width_addr]

theorem header_bound : Cost (fun i : I => (i.T.ChildHeader i.a Δ (degreeBound i.S i.T Δ)).width) := by
  have h := (long_const 2).add ((child_slots P Δ d).rate.short.long.mul (long_const 2))
  refine (expanded P d (Long.row h)).mono fun i => ?_
  simp only [Template.ChildHeader, Group.Flags, Format.width_vec, Format.width_pair]
  rw [Format.width_bit]

theorem raw_bound : Cost (fun i : I => (i.T.Raw i.a (b P) Δ (degreeBound i.S i.T Δ)).width) := by
  have hb : Cost (fun _ : I => Format.bit.width) := (long_const _).row.cost
  refine ((status_bound P d).add (hb.add ((graph_bound P Δ d).add (counted_bound P d)))).mono fun i => ?_
  rw [Template.Raw, Tile.raw, Format.width_pair, Format.width_pair, Format.width_pair]

theorem headed_bound : Cost (fun i : I => (i.T.Headed i.a (b P) Δ (degreeBound i.S i.T Δ)).width) := by
  refine ((raw_bound P Δ d).add (header_bound P Δ d)).mono fun i => ?_
  rw [Template.Headed, Format.width_pair]

theorem output_bound {A : I → Format} (h : Short (fun i => (A i).width)) :
    Cost (fun i : I => (Tile.output i.m i.a i.n (A i)).width) := by
  refine (expanded P d h.groups).mono fun i => ?_
  rw [Tile.output, Format.width_vec, Format.width_vec]

end Unification.OmegaNetworks.BatchDescent.Beat
end

/-! # Cost of simultaneous history updates with long host addresses -/

noncomputable section
namespace Unification.OmegaNetworks.BatchDescent.Beat
open Assembly Packing Phase Phase.Case Coloring Window

variable {F : Type} [Field F] (P : Gadget F) (Δ d : ℕ)
local notation "I" => Case F P.b d

private abbrev slot (i : I) := i.T.degree i.a Δ (degreeBound i.S i.T Δ)
private abbrev label (i : I) := i.T.Label i.a Δ (degreeBound i.S i.T Δ)
  (book P i.S i.T i.v i.h.vpos) (e Δ i.R) (cap P i.S i.T i.v i.h.vpos Δ i.R)
  (meter i.S Δ i.R) (i.T.Pointers (e Δ i.R))

theorem pair_cost {A B : I → Format} (h : Cost (fun i => (A i).width)) (k : Cost (fun i => (B i).width)) :
    Cost (fun i => ((A i).pair (B i)).width) :=
  (h.add k).mono fun _ => (Format.width_pair ..).le

private theorem walk_bound : Short (fun i : I => (Walks 8 i.T.scheme.d (i.T.WithCount i.a (b P))).width) := by
  refine ((radius_factor P d).mul (count_bound P d)).mono fun i => ?_
  rw [Walks, Format.width_vec]

private theorem incoming_bound : Cost (fun i : I =>
    (Tile.incoming i.m i.T.scheme.d i.a i.n (slot P Δ d i) (i.T.WithCount i.a (b P))).width) := by
  have masks : Cost (fun i : I => (Format.vec i.m (Tile.mask i.T.scheme.d i.n (slot P Δ d i))).width) := by
    refine (mask_bound P Δ d).long.row.hosts.mono fun i => ?_
    rw [Format.width_vec]
  have h := pair_cost P d masks (grouped P d (walk_bound P d))
  have hb : Cost (fun _ : I => Format.bit.width) := (long_const _).row.cost
  exact pair_cost P d (status_bound P d) (pair_cost P d hb h)

private theorem tile_bound : Cost (fun i : I =>
    Tile.cost i.m i.T.scheme.d i.a i.n (slot P Δ d i) (i.T.WithCount i.a (b P)) (label P Δ d i)) := by
  have h := ((short_const 1).add ((short_const 137).mul (word_bound P Δ d))).add (label_bound P Δ d)
  refine (((incoming_bound P Δ d).scale 4).add (expanded P d (Short.groups h))).mono fun i => ?_
  rw [Tile.cost, mul_assoc]

private theorem bank_bound : Cost (fun i : I => Tile.bankCost i.m i.T.scheme.d i.a i.n (slot P Δ d i)
    (i.T.WithCount i.a (b P)) (walk P i.T i.r) (accessCost (i.m + i.T.scheme.d) (walk P i.T i.r))
    (precision i.S i.T Δ i.r)) := by
  have hp : Long (fun i : I => precision i.S i.T Δ i.r) :=
    ((size_bound P d).add (mask_factor P d).long).add (child_slots P Δ d).rate.short.long
  have hv : Case.Row (fun i : I => walk P i.T i.r) := (walk_bound P d).groups
  have h := Mixed.long Case.m (((long_const 100).add (hosts.add (radius_factor P d).long)).pow 20)
  have k := expanded P d (Long.row (((long_const 100).add hp).pow 40))
  exact (((raw_bound P Δ d).scale 24).add ((h.add k).scale 4)).add
    ((read_bound P.b d Case.slots.rate.short hv).scale 9)

theorem issueCost_bound : Cost (fun i : I => issueCost P i.S i.T i.v i.h.vpos Δ i.R i.r) := by
  have h₀ := headed_bound P Δ d
  have h₁ := pair_cost P d (graph_bound P Δ d) (header_bound P Δ d)
  have h₂ := raw_bound P Δ d
  have h₃ := output_bound P d (label_bound P Δ d)
  have h₄ := pair_cost P d (next_bound P Δ d) (output_bound P d (pointers_bound P Δ d))
  have N := (bank_bound P Δ d).add (tile_bound P Δ d)
  have keep := (h₀.add (h₁.scale 2)).scale 4
  have run := ((h₀.add (h₂.scale 2)).scale 4).add N
  exact ((h₀.scale 20).add (keep.add run)).add (((pair_cost P d h₁ h₃).add (h₄.scale 2)).scale 4)

end Unification.OmegaNetworks.BatchDescent.Beat
end

/-! # Cost of choosing a layout and constructing the common graph masks -/

noncomputable section
namespace Unification.OmegaNetworks.BatchDescent.Beat
open Assembly Packing Phase Phase.Case Coloring

variable {F : Type} [Field F] (P : Gadget F) (Δ d : ℕ)
local notation "I" => Case F P.b d

theorem groupInput_bound : Cost (fun i : I => (i.T.groupInput i.a).width) := by
  have hd : Long (fun i : I => 2 ^ i.T.scheme.d) := Case.slots.rate.short.long
  have hn := Long.row (hd.mul hosts)
  have hf := Long.row (hd.mul (long_const 2))
  have hv : Case.Row (fun i : I => 2 ^ i.a * (2 ^ i.n * i.T.count)) :=
    Short.groups (tiles.rate.short.mul counters)
  refine (Row.hosts (hn.add ((long_const 1).row.add (hf.add hv)))).mono fun i => ?_
  simp only [Template.groupInput, Group.Input, Fmt.bank, Group.Parcel, Group.Flags, Format.width_vec,
    Format.width_pair, Format.width_addr]
  rw [Format.width_bit]

private theorem childInput_bound : Cost (fun i : I => (Child.Input i.m i.T.scheme.d).width) := by
  have hd : Long (fun i : I => 2 ^ i.T.scheme.d) := Case.slots.rate.short.long
  refine (Mixed.long Case.m (hd.mul ((long_const 1).add hosts))).mono fun i => ?_
  simp only [Child.Input, Format.width_vec, Format.width_pair, Format.width_addr]
  rw [Format.width_bit]

private theorem nav_bound {q : I → ℕ} (h : Short (fun i => 2 ^ (q i))) :
    Cost (fun i : I => i.T.navCost i.a (q i)) := by
  have bits := ((long_const 100).add ((size_bound P d).add h.long)).pow 201
  exact (((format_bound P d).add ((groupInput_bound P d).scale 3)).add
    ((childInput_bound P d).scale 68)).add (expanded P d (Long.row bits))

private theorem childCost_bound : Cost (fun i : I => i.T.childCost i.a Δ (degreeBound i.S i.T Δ)) := by
  have h := format_bound P d
  have s := h.add ((status_bound P d).scale 34)
  exact (((h.scale 5).add s).add (nav_bound P d (child_slots P Δ d).rate.short)).scale 4

private theorem headerCost_bound : Cost (fun i : I => i.T.headerCost i.a Δ (degreeBound i.S i.T Δ)) := by
  have h := format_bound P d
  have s := status_bound P d
  have p := (child_slots P Δ d).rate.short
  have q : Short (fun i : I => 2 ^ (Child.nextWidth i.n Δ i.T.scheme.d)) := by
    refine p.mono fun i => ?_
    simp only [Template.degree, Template.bound, i.h.core, Bool.false_eq_true, ↓reduceIte]
    rfl
  have bits := ((long_const 100).add (((size_bound P d).add p.long).add q.long)).pow 16
  have flags : Cost (fun i : I => (Format.vec (i.T.size i.a)
      (.vec (i.T.degree i.a Δ (degreeBound i.S i.T Δ)) .bit)).width) := by
    refine (expanded P d p.long.row).mono fun i => ?_
    rw [Format.width_vec, Format.width_vec, Format.width_bit, mul_one]
  have h₁ := ((h.scale 5).add (h.add (s.scale 34))).add (h.add (s.scale 2))
  have h₂ := (((h.scale 5).add (nav_bound P d p)).add (nav_bound P d q)).add (expanded P d (Long.row bits))
  have h₃ := (pair_cost P d (pair_cost P d s s) flags).add ((header_bound P Δ d).scale 34)
  exact (((h.scale 5).add h₁).add h₂).add h₃

theorem groups_cost {f : I → ℕ} (hf : Short f) : Cost (fun i : I => 2 ^ (i.m + i.a) * f i) := by
  simpa only [pow_add, mul_assoc] using hf.groups.hosts

private theorem groups_width {A : I → Format} (h : Short (fun i => (A i).width)) :
    Cost (fun i : I => (Format.vec (i.m + i.a) (A i)).width) :=
  (groups_cost P d h).mono fun _ => (Format.width_vec ..).le

private theorem entries_bound : Cost (fun i : I => (i.T.Entries i.a (b P)).width) := by
  refine ((seats_bound P d).mul (short_const (Side.Entry (b P)).width)).mono fun i => ?_
  simp only [Template.Entries, Branches.Marked, Fmt.width_pi, Finset.sum_const, Finset.card_univ, smul_eq_mul]
  rfl

private theorem markCost_bound : Cost (fun i : I => i.T.markCost i.a (b P)) := by
  have p := pollRow_bound P d
  have s := side_bound P d
  have x := ((poll_bound P d).add ((groups_width P d p).scale 2)).scale 4
  have y := groups_cost P d (((short_const 1).add p).add s)
  have z := ((groups_width P d s).add ((entries_bound P d).scale 2)).scale 4
  exact (x.add y).add z

private theorem layoutCost_bound : Cost (fun i : I => i.T.layoutCost i.a (b P) (profile P)) := by
  have hc := seats_bound P d
  have h : Cost (fun i : I => 2 ^ (i.m + i.a + (i.n + i.T.scheme.e))) := by
    refine hc.mono fun i => ?_
    rw [Fintype.card_congr (i.T.seatIndex i.a).symm, Fintype.card_fin]
  have g : Cost (fun i : I => (Side.Input (i.m + i.a + (i.n + i.T.scheme.e)) (b P)).width) :=
    (h.mul (short_const (Side.Entry (b P)).width)).mono fun _ => (Format.width_vec ..).le
  have mark := (markCost_bound P d).add (hc.mul (short_const (Branches.charge (b P))))
  exact (mark.add (((entries_bound P d).add (g.scale 2)).scale 4)).add
    ((h.mul (short_const ((100 + profile P) ^ 8))).scale 4)

private theorem rawCost_bound : Cost (fun i : I =>
    i.T.rawCost i.a (b P) Δ (degreeBound i.S i.T Δ) (profile P)) := by
  have p := poll_bound P d
  have c := counted_bound P d
  have hb : Cost (fun _ : I => Format.bit.width) := (long_const _).row.cost
  have copies := pair_cost P d (format_bound P d) (pair_cost P d p p)
  have fields := pair_cost P d (pair_cost P d (status_bound P d) (graph_bound P Δ d)) (pair_cost P d hb c)
  have x := (p.add (copies.scale 2)).scale 4
  have y := (childCost_bound P Δ d).add ((layoutCost_bound P d).add ((p.add (c.scale 2)).scale 4))
  exact (x.add y).add ((fields.add ((raw_bound P Δ d).scale 2)).scale 4)

theorem headedCost_bound : Cost (fun i : I => headedCost P i.S i.T Δ i.r) := by
  have p := poll_bound P d
  have x := (p.add ((pair_cost P d p (format_bound P d)).scale 2)).scale 4
  exact x.add ((rawCost_bound P Δ d).add ((headerCost_bound P Δ d).scale 4))

end Unification.OmegaNetworks.BatchDescent.Beat
end

/-! # Costs of the input, exterior history and scalar sweep of a contraction -/

noncomputable section
namespace Unification.OmegaNetworks.BatchDescent.Beat
open Packing Phase Phase.Case
variable {F : Type} [Field F] (P : Gadget F) (Δ d : ℕ)
local notation "I" => Case F P.b d

theorem input_bound : Cost (fun i : I => (In P i.S i.T i.r).width) :=
  pair_cost P d Child.parent.full (candidate_bound P d)

theorem sweepCost_bound :
    Cost (fun i : I => Snapshot.sweepCost i.S (next P i.S i.T i.v i.h.vpos Δ i.R i.a)) :=
  (child_bound P Δ d).sweep

theorem secondCost_bound : Cost (fun i : I => secondCost P i.S i.T i.v i.h.vpos Δ i.R i.r) := by
  have hm : Cost (fun i : I => (Mid P i.S i.T Δ i.r).width) :=
    pair_cost P d (headed_bound P Δ d) Child.current
  have hg := gather_bound (F := F) P.b d Child.parent.neighbors Child.parent.row
  have H := child_bound P Δ d
  have hs := H.gather (c := fun i => accessCost (i.m + i.T.scheme.d) (origin i.S i.T)) hg
  have hk := H.carry (k := fun i => i.T.scheme.d + 1) (A := fun i => Mid P i.S i.T Δ i.r) Child.fan hm
  refine ((((hm.scale 100).add (issueCost_bound P Δ d)).add hs).add hk).mono fun i => ?_
  simp only [secondCost, origin, Case.a, Case.m, Case.height, le_refl]

end Unification.OmegaNetworks.BatchDescent.Beat
end

/-! # Preparation cost with common addresses and short per-block records -/

noncomputable section
namespace Unification.OmegaNetworks.BatchDescent.Beat

open Assembly Packing Phase Phase.Case Coloring

variable {F : Type} [Field F] (P : Gadget F) (d : ℕ)
local notation "I" => Case F P.b d

private theorem parcel_bound : Case.Row (fun i : I => parcel i.T i.r) := by
  have hd : Long (fun i : I => 2 ^ i.T.scheme.d) := Case.slots.rate.short.long
  have hv : Case.Row (fun i : I => 2 ^ i.a * (2 ^ i.n * i.T.count)) :=
    Short.groups (tiles.rate.short.mul counters)
  refine ((long_const 1).row.add ((Long.row (hd.mul (long_const 2))).add hv)).mono fun i => ?_
  simp only [parcel, Group.Parcel, Group.Flags, Format.width_vec, Format.width_pair, Format.width_addr]
  rw [Format.width_bit]

private theorem labels_bound : Case.Row (fun i : I => labels i.T i.r) := by
  refine (groupLabels_bound P d).groups.mono fun i => ?_
  rw [labels, Window.LabelSet, Format.width_vec]

private theorem request_bound : Cost (fun i : I => (i.T.Request i.a (b P)).width) :=
  pair_cost P d (format_bound P d) (candidate_bound P d)

private theorem fields_bound :
    Cost (fun i : I => (Window.Fields i.T.scheme i.a i.n (b P)).width) := by
  have hs : Cost (fun i : I => i.T.scheme.format.width) :=
    (format_bound P d).mono fun i => by rw [Template.format, Format.width_pair]; exact Nat.le_add_right ..
  have ht : Cost (fun i : I => (Window.Tags i.T.scheme i.a i.n).width) :=
    (labels_bound P d).hosts.mono fun i => by rw [Window.Tags, Format.width_vec]; exact le_rfl
  exact pair_cost P d hs (pair_cost P d ht (pair_cost P d (colors_bound P d).long.row.cost (candidate_bound P d)))

private theorem patchCost_bound :
    Cost (fun i : I => Group.patchCost i.m i.T.scheme.d i.a i.n i.T.count (parcel i.T i.r)
      (accessCost (i.m + (i.T.scheme.d + 1) * i.n) (parcel i.T i.r))) := by
  have hp := path_factor P d
  have hw := parcel_bound P d
  have patches : Cost (fun i : I => (Group.Patches i.m i.T.scheme.d i.a i.n i.T.count).width) :=
    (groups_cost P d (patch_bound P d)).mono fun i => by rw [Group.Patches, Format.width_vec]
  have loads : Cost (fun i : I => (Format.vec i.m (.vec ((i.T.scheme.d + 1) * i.n)
      (Group.Parcel i.T.scheme.d i.a i.n i.T.count))).width) :=
    (Row.hosts (hw.left hp)).mono fun i => by rw [Format.width_vec, Format.width_vec]; exact le_rfl
  have cost := Mixed.long Case.m (((long_const 100).add (hosts.add hp.long)).pow 220)
  exact (((((groupInput_bound P d).add patches).add loads).add cost).scale 1000).add (gather_bound P.b d hp hw)

private theorem election_bound {c w : I → ℕ} (hc : Short (fun i => 2 ^ c i)) (hw : Short w) :
    Cost (fun i : I => 2 ^ c i * (2 ^ (i.m + i.a) * (100 + w i) ^ 5 +
      (100 + (c i + (w i + (i.m + i.a)))) ^ 42)) := by
  have h := groups_cost P d (((short_const 100).add hw).pow 5)
  have hm : Long (fun i : I => i.m + i.a) := hosts.add Case.groups.rate.short.long
  have h' := ((long_const 100).add (hc.long.of_exp.add (hw.long.add hm))).pow 42
  exact (h.add (Long.row h').cost).left hc

private theorem groupCost_bound :
    Cost (fun i : I => Group.cost (i.m + i.a) ((i.T.scheme.d + 1) * i.n) i.n i.T.count) := by
  have hn : Short (fun i : I => 2 ^ i.n) := tiles.rate.short
  exact ((groups_cost P d ((short_const 1).add (groupArity_bound P d))).scale 100).add
    ((election_bound P d hn hn.of_exp).scale 4)

private theorem light_bound : Cost (fun i : I => i.T.lightCost i.a (b P)) := by
  have hc := colors_bound P d
  have hv := vote_bound P d
  have hr := pollRow_bound P d
  have hp := poll_bound P d
  have polls : Cost (fun i : I => (i.T.Polls i.a (b P)).width) :=
    (groups_cost P d hr).mono fun i => by rw [Template.Polls, Format.width_vec]
  have votes : Cost (fun i : I => (i.T.Votes i.a).width) :=
    (groups_cost P d hv).mono fun i => by rw [Template.Votes, Format.width_vec]
  have ht := groups_cost P d (((short_const 1).add hr).add hv)
  have he := election_bound P d (child_factor P d) ((seat_factor P d).of_exp.add (short_const 1))
  have cost := (((hp.add (polls.scale 2)).scale 4).add ht).add (((votes.scale 3).add he).scale 4)
  have hdr := (cost.add (long_const 1).row.cost).add (Long.row (child_factor P d).long.of_exp).cost
  exact (hdr.add hc.long.row.cost).add ((pair_cost P d hp hc.long.row.cost).scale 40)

theorem prepareCost_bound : Cost (fun i : I => prepareCost P i.T i.r) := by
  have hr := request_bound P d
  have hf := fields_bound P d
  have elected : Cost (fun i : I => (i.T.Elected i.a).width) :=
    (groups_cost P d (groupLabels_bound P d)).mono fun i => by rw [Template.Elected, Format.width_vec]
  have hv := gather_bound P.b d Case.slots.rate.short (labels_bound P d)
  have records := (hf.add (grouped P d (source_bound P d))).scale 100
  have install : Cost (fun i : I => 2 ^ i.m * 2 ^ i.a * 2 ^ i.n * (1 + i.T.tableWidth)) := by
    refine (groups_cost P d (tiles.rate.short.mul ((short_const 1).add (tableWidth_bound P d)))).mono fun i => ?_
    rw [pow_add, mul_assoc]
  have gather := (hv.add records).add install
  have setup := (((hr.add (groupInput_bound P d)).add elected).add hf).scale 200
  have collect := ((setup.add (patchCost_bound P d)).add (groupCost_bound P d)).add gather
  exact ((hr.scale 40).add collect).add (light_bound P d)

end Unification.OmegaNetworks.BatchDescent.Beat
end

/-! # Local load, mass and code budgets for one batch contraction -/

noncomputable section
namespace Unification.OmegaNetworks.BatchDescent.Beat
open Packing Assembly
open scoped Classical

variable {F : Type} [Field F] {x y : Wire} {P : Gadget F}
  {S : Setup F x y} {T : Template F} {z Δ : ℕ} {R : Budget} {w r d K : ℕ} {σ : ℝ}
  (h : Phase.Input S T R w r P.b (P.b * z) z d K σ)
  (q : (frame S T (P.b * z) Δ R).state) (s : Poll h q) (i : s.choices) (hd : 0 < Δ)

local notation "t" => ticket h q s i
local notation "hc" => degree_le S T Δ
local notation "hb" => choices P
local notation "H" => Template.Branch.layout t hc
local notation "A" => Template.Branch.state t hb
local notation "B₁" => (gain Δ * R.load)
local notation "M" => book P S T z h.vpos

include hd in
theorem estimates :
    (H).Bounded ((4 * Δ) ^ 900) ((4 * degreeBound S T Δ) ^ 900) ((B₁ : ℕ)* (S.z : ℝ)) ∧
    ((H).X : ℝ) ≤ P.ratio * R.width + (S.fringe.Z + σ) ∧
    S.first.Preserves H ∧ ((H).mass : ℝ) ≤ R.mass + 2 * R.width ∧
    S.first.Tracks H (((Δ + 1) * 2) * R.reach) := by
  obtain ⟨bounds, width, preserve, mass, tracks⟩ :=
    (t).estimates hc hd (slack_pos h) (by positivity) q.property.bounded
  refine ⟨⟨bounds.1, bounds.2.1, ?_⟩, ?_, q.val.preserved.trans preserve, ?_,
    q.property.tracks.trans tracks h.height (Nat.sub_le _ _)⟩
  · intro v j
    refine (bounds.2.2 v j).trans ?_
    simp only [gain, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, mul_assoc]
    gcongr; norm_num
  · exact width.trans (add_le_add_left (mul_le_mul_of_nonneg_left q.property.width P.ratio_bounds.1) _)
  · rw [mass, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
    exact add_le_add q.property.mass (mul_le_mul_of_nonneg_left q.property.width (by norm_num))

include hd in
theorem mass : (H).mass ≤ S.cap :=
  Nat.cast_le.mp ((estimates h q s i hd).2.2.2.1.trans h.history)

private theorem widths (j : (t).p.post.toPresentation.BorderSpan) :
    (t).p.post.toPresentation.borderWidth j = S.U :=
  q.val.exterior_width _ j.property.2 j.property.1

include hd in
theorem room : (A).Room (e Δ R) := by
  apply (t).room hb hd (by positivity) q.property.bounded
  · have hh := Nat.le_pow_clog (by decide : 1 < 2) B₁
    have hv : B₁ * S.z ≤ 2 ^ (e Δ R) * z := Nat.mul_le_mul hh (scale_le h)
    unfold gain at hv
    rw [← mul_assoc]
    exact_mod_cast hv
  · intro j
    exact h.ceiling.trans_eq (widths h q s i j).symm

local notation "rm" => room h q s i hd

theorem tagged : (A).Charged (M).ord S.z R.tag := fun v => q.property.tagged v.1 v.2

theorem ready : (t).Ready hb hc M rm (cap P S T z h.vpos Δ R) := by
  refine (t).fitted hb hc hd M rm q.property.neutral ?_ (tagged h q s i) h.zpos
    (mass h q s i hd) (estimates h q s i hd).1.2.2 le_rfl
  intro j
  exact History.Book.represent T.scheme P z h.vpos T.order {S.U}
    (Finset.mem_singleton.mpr (widths h q s i j))

include hd in
theorem valid : (meter S Δ R).Valid H := by
  have hU : S.z ≤ S.U := (scale_le h).trans ((Nat.le_mul_of_pos_left _ P.pos).trans h.ceiling)
  have hn : 2 ^ S.discount * B₁ * S.z < 2 ^ (c S Δ R) :=
    (Nat.mul_le_mul_left _ hU).trans_lt (Nat.lt_of_succ_le (Nat.le_pow_clog (by decide) _))
  have ht : (2 : ℝ) ^ S.discount * ((B₁ : ℕ) * (S.z : ℝ)) < 2 ^ (c S Δ R) := by
    rw [← mul_assoc]
    exact_mod_cast hn
  have scale : (B₁ : ℕ) * (S.z : ℝ) < 1 * (2 : ℝ) ^ (c S Δ R) := by
    rw [one_mul]
    exact (le_mul_of_one_le_left (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
      (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2))).trans_lt ht
  exact Template.Meter.valid_of_charge (H) (c S Δ R) _ (mass h q s i hd)
    (estimates h q s i hd).1.2.2 scale ht (fun _ => ⟨1, Nat.cast_one.symm⟩)

end Unification.OmegaNetworks.BatchDescent.Beat
end

/-! # The selected contraction, including exterior stack names -/

noncomputable section
namespace Unification.OmegaNetworks.BatchDescent.Beat
open Packing Assembly
open scoped Classical

variable {F : Type} [Field F] {x y : Wire} {P : Gadget F}
  {S : Setup F x y} {T : Template F} {z Δ : ℕ} {R : Budget} {w r d K : ℕ} {σ : ℝ}
  (h : Phase.Input S T R w r P.b (P.b * z) z d K σ)
  (q : (frame S T (P.b * z) Δ R).state) (s : Poll h q) (i : s.choices) (hd : 0 < Δ)

local notation "a" => (T.scheme.h - r)
local notation "t" => ticket h q s i
local notation "hc" => degree_le S T Δ
local notation "hb" => choices P
local notation "H" => Template.Branch.layout t hc
local notation "M" => book P S T z h.vpos
local notation "𝓒" => cap P S T z h.vpos Δ R
local notation "𝓚" => meter S Δ R
local notation "rm" => room h q s i hd
local notation "Y" => next P S T z h.vpos Δ R a

abbrev emitted := (t).encodes hb hc M rm 𝓒 𝓚 hd (ready h q s i hd) (valid h q s i hd)
abbrev move := (t).move hb hc M rm 𝓒

def result (hr : (Δ + 1) * 2 ≤ K) : Snapshot.Data S Y z where
  rows := (t).output hb hc M rm 𝓒 𝓚
  G := H
  encodes := emitted h q s i hd
  trail := (move h q s i hd).update S.d q.val.trail
  tracks := by
    have env := estimates h q s i hd
    have slots : 0 < S.d := by
      have hh : 0 < K := by omega
      exact (Nat.mul_pos (by norm_num) (Nat.mul_pos hh h.reach)).trans_le h.origins
    refine q.val.tracks.update ((t).move_agrees hb hc M rm 𝓒 (ready h q s i hd)) (reserve h) slots ?_
    intro v
    exact (S.origins H (emitted h q s i hd).post env.2.2.1
      (env.2.2.2.2.mono (Nat.mul_le_mul_right _ hr)) (reserve h) h.trivalent v).trans h.origins
  preserved := (estimates h q s i hd).2.2.1

variable (hr : (Δ + 1) * 2 ≤ K)

theorem tagged_result : (result h q s i hd hr).Tagged (R.tag + added P S T z h.vpos Δ R a) := by
  intro v j hv
  rw [added, ← add_assoc]
  exact (t).charged_after hb hc M rm (ready h q s i hd) 𝓚
    (tagged h q s i) h.zpos (scale_le h) (v, j) hv

include hd hr in
theorem expands (u : Val S.input) (v : Val S.output) :
    ∑ i, (result h q s i hd hr).G.diagram.eval u v = q.val.G.diagram.eval u v :=
  s.group.eval_contract s.matching P (q.val.G.regroup a (Nat.sub_le _ _)).units h.vpos u v

private theorem core_growth (hΔ : 3 ≤ Δ) : (4 * Δ) ^ 900 ≤ Δ ^ degreePower := by
  have hs : 4 ≤ Δ ^ 2 := by nlinarith
  have grow (n : ℕ) : (4 * Δ) ^ n ≤ Δ ^ (3 * n) := by
    rw [pow_mul]
    exact Nat.pow_le_pow_left ((Nat.mul_le_mul_right Δ hs).trans_eq (pow_succ _ _).symm) _
  have h := grow 900
  rw [show 3 * (900 : ℕ) = degreePower from rfl] at h
  exact h

set_option maxHeartbeats 600000 in
theorem preserved (hΔ : 3 ≤ Δ) (hg : gain Δ ≤ K)
    (ht : added P S T z h.vpos Δ R a ≤ (Phase.rate S T r R) ^ K) :
    Ready (Δ ^ degreePower) (Phase.after S T r R K P.ratio 1 σ) (result h q s i hd hr).sweep := by
  obtain ⟨bounds, width, _, mass, tracks⟩ := estimates h q s i hd
  let E := result h q s i hd hr
  refine ⟨⟨((t).v.1.1, (t).v.2)⟩, E.sweep_neutral, ?_, ⟨?_, ?_, ?_⟩,
    tracks.mono (Nat.mul_le_mul_right R.reach hr), ?_, mass⟩
  · apply (E.sweep_tagged _).mpr
    intro v j hv
    refine ((tagged_result h q s i hd hr) v j hv).trans ?_
    exact Nat.mul_le_mul_right _ (Nat.add_le_add_left ht _)
  · exact fun j => (bounds.1 j).trans (core_growth hΔ)
  · intro j
    have he : Fintype.card E.sweep.G.V ≤ 2 ^ (Y).scheme.m := by
      simpa using Fintype.card_le_of_injective _ E.sweep.encodes.post.host.injective
    exact (Finset.card_le_univ _).trans (he.trans (Nat.le_add_left _ _))
  · intro v j
    change (H).load v j ≤ (K * R.load : ℕ) * (S.z : ℝ)
    exact (bounds.2.2 v j).trans (mul_le_mul_of_nonneg_right
      (Nat.cast_le.mpr (Nat.mul_le_mul_right _ hg)) (Nat.cast_nonneg _))
  · change ((H).X : ℝ) ≤ P.ratio * R.width + 1 * (S.fringe.Z + σ)
    rw [one_mul]
    exact width

end Unification.OmegaNetworks.BatchDescent.Beat
end

/-! # Printing the next table names and updating their exterior labels -/

noncomputable section
namespace Unification.OmegaNetworks.BatchDescent.Beat
open Packing Assembly Coloring
open scoped Classical

variable {F : Type} [Field F] {x y : Wire} {P : Gadget F}
  {S : Setup F x y} {T : Template F} {z Δ : ℕ} {R : Budget} {w r d K : ℕ} {σ : ℝ}
  (h : Phase.Input S T R w r P.b (P.b * z) z d K σ)
  (s : ∀ q : (frame S T (P.b * z) Δ R).state, Poll h q)
  (hd : 0 < Δ) (hr : (Δ + 1) * 2 ≤ K)

local notation "a" => (T.scheme.h - r)
local notation "hc" => degree_le S T Δ
local notation "hb" => choices P
local notation "M" => book P S T z h.vpos
local notation "𝓒" => cap P S T z h.vpos Δ R
local notation "𝓚" => meter S Δ R
local notation "Y" => next P S T z h.vpos Δ R a
local notation "A" => Mid P S T Δ r
local notation "j" => (T.scheme.m + T.scheme.d)

abbrev Path := Σ q : (frame S T (P.b * z) Δ R).state, (s q).choices

def mid (i : Path h s) : (A).obj :=
  ((ticket h i.1 (s i.1) i.2).head hb, i.1.val.rows.1, i.1.val.trail)

theorem second : ∃ table : Table F, Processor.arity table = issueWidth P S T z h.vpos Δ R r ∧
    ∀ {u : ℕ} {L : Set (Table F)}, 3 ≤ u → table ∈ L → issueWidth P S T z h.vpos Δ R r ≤ u →
    (∀ v, Access F u L j v (accessCost j v)) →
    Computes F u L A (S.format Y) (mid h s)
      (fun i => (result h i.1 (s i.1) i.2 hd hr).code) (fun _ => 1)
      (secondCost P S T z h.vpos Δ R r) := by
  let q (i : Path h s) := ticket h i.1 (s i.1) i.2
  let E := T.Headed a (b P) Δ (degreeBound S T Δ)
  let D := Saved S T
  let rm (i : Path h s) := room h i.1 (s i.1) i.2 hd
  obtain ⟨table, hwidth, hgate⟩ := T.trace_net hb hc M 𝓒 𝓚 q rm (fun i => ready h i.1 (s i.1) i.2 hd)
  refine ⟨table, hwidth, ?_⟩
  intro u L hu hm hw acc
  let l := precision S T Δ r
  have hl : T.size a ≤ l := (Nat.le_add_right ..).trans (Nat.le_add_right ..)
  have hh : 2 ^ (Window.Tile.radius T.scheme.d + ((T.scheme.h - a) + 1)) ≤ l :=
    (Nat.le_add_left ..).trans (Nat.le_add_right ..)
  have hq : 2 ^ (T.degree a Δ (degreeBound S T Δ)) ≤ l := Nat.le_add_left ..
  have gate := hgate hu hm hw (acc (walk P T r)) le_rfl hl hh hq
  have left : Circuit F A E Prod.fst ((A).width + 2 * E.width) :=
    Circuit.project Sum.inl (fun _ _ => rfl)
  have right : Circuit F A D Prod.snd ((A).width + 2 * D.width) :=
    Circuit.project Sum.inr (fun _ _ => rfl)
  have labels := (Computes.of_map (x := mid h s) (L := L) (Map.circuit hu left) (fun _ => rfl)).comp gate
  have read := Computes.of_map (x := mid h s) (L := L) (Map.circuit hu right) (fun _ => rfl)
  simp only [one_mul] at labels
  let mv (i : Path h s) := move h i.1 (s i.1) i.2 hd
  have hw' := Trail.propagate hu S.d (acc (origin S T)) le_rfl
    (fun i : Path h s => i.1.val.rows.1) (fun i : Path h s => i.1.val.trail)
    mv (T.parent a) (fun i => i.1.val.encodes.reciprocal) (fun _ => rfl) labels read
  refine hw'.mono ?_
  unfold secondCost issueCost
  apply Nat.add_le_add_right
  apply Nat.add_le_add_right
  have he : (A).width = E.width + D.width := Format.width_pair ..
  unfold l
  omega

end Unification.OmegaNetworks.BatchDescent.Beat
end

/-!
# Summing the selector tape in one batch subround

Selectors have a unique representation and an invalid selector has
zero weight. The resulting next state includes the transported
exterior names. The final scalar withdrawal restores neutrality.
-/

noncomputable section
namespace Unification.OmegaNetworks.BatchDescent.Beat
open Packing Assembly Coloring
open scoped Classical

variable {F : Type} [Field F] {x y : Wire} {P : Gadget F}
  {S : Setup F x y} {T : Template F} {z Δ : ℕ} {R : Budget} {w r d K : ℕ} {σ : ℝ}
  (h : Phase.Input S T R w r P.b (P.b * z) z d K σ)

local notation "a" => (T.scheme.h - r)
local notation "B₁" => Phase.after S T r R K P.ratio 1 σ
local notation "Y" => next P S T z h.vpos Δ R a
local notation "X" => frame S T (P.b * z) Δ R
local notation "Z" => T.Candidate a (b P)

def interim (Δ : ℕ) := Snapshot.restrict (fun e : Snapshot.Data S
  (next P S T z h.vpos Δ R (T.scheme.h - r)) z => Ready (Δ ^ degreePower) B₁ e.sweep)

variable (hd : 3 ≤ Δ) (hr : (Δ + 1) * 2 ≤ K) (hg : gain Δ ≤ K)
  (ht : added P S T z h.vpos Δ R (T.scheme.h - r) ≤ (Phase.rate S T r R) ^ K)

private def assign (s : ∀ q : (X).state, Poll h q) : Selected X (interim h Δ) Z where
  choice q := (s q).choices
  index q := (s q).selector (choices P)
  next q i := ⟨result h q (s q) i (by omega) hr, preserved h q (s q) i (by omega) hr hd hg ht⟩
  scalar _ _ := 1
  expands q x y := by
    simp only [one_mul]
    exact (expands h q (s q) (by omega) hr x y).symm

private theorem start_at (s : ∀ q : (X).state, Poll h q) (i : Path h s) :
    start (P := P) (r := r) i.1 (((s i.1).selector (choices P)).write i.2) = mid h s i :=
  Prod.ext ((ticket h i.1 (s i.1) i.2).headed_eq (choices P)) rfl

set_option maxHeartbeats 650000 in
include hd hr hg ht in
theorem controller (hk : 2 ^ (k Δ) ≤ K) (hq : d + 1 ≤ K) :
    ∃ gate : Table F, Processor.arity gate = issueWidth P S T z h.vpos Δ R r ∧
      Transforms F (scale h Δ) (allowed h Δ gate) X (frame S (Y).sweep z (Δ ^ degreePower) B₁)
        (totalCost P S T z h.vpos Δ R r) := by
  have pos : 0 < Δ := by omega
  let s (q : (X).state) := Classical.choice (elect h q pos hk)
  obtain ⟨gate, hw, hnet⟩ := second h s pos hr
  refine ⟨gate, hw, ?_⟩
  let L := allowed h Δ gate
  have fit := fits (Δ := Δ) h
  unfold arity at fit
  have h₁ := first h gate hk hq s
  have h₂ := hnet (L := L) (three h) (Or.inr (Finset.mem_insert_self ..)) (by omega)
    (fun v => (access h gate hk hq v).1)
  have eqn : mid h s = fun i : Path h s =>
      start (P := P) (r := r) i.1 (((s i.1).selector (choices P)).write i.2) :=
    funext fun i => (start_at h s i).symm
  rw [eqn] at h₂
  let Q := assign h hd hr hg ht s
  have run := Transforms.checked (three h) Q (fun i c _ _ => start (P := P) (r := r) i c)
    (h₁.restrict Prod.fst) (h₂.restrict Prod.fst)
  have hs : Snapshot.sweepTable Y ∈ L := Or.inr (Finset.mem_insert_of_mem (Finset.mem_insert_self ..))
  refine run.comp (Snapshot.sweep (fun _ h => h) (three h) ?_ hs)
  exact (Nat.le_add_left ..).trans fit

end Unification.OmegaNetworks.BatchDescent.Beat
end

/-! # Uniformizing the estimates for a wire-saving phase -/

noncomputable section
namespace Unification.OmegaNetworks.BatchDescent.Beat
open Packing Assembly Coloring Phase
open scoped Classical

variable {F : Type} [Field F] {x y : Wire} {P : Gadget F}
  {S : Setup F x y} {T : Template F} {z Δ : ℕ} {R : Budget} {w r d K : ℕ} {σ : ℝ}
  (h : Phase.Input S T R w r P.b (P.b * z) z d K σ) (gate : Table F)

local notation "a" => (T.scheme.h - r)
local notation "Y" => next P S T z h.vpos Δ R a

theorem few : (tables h Δ gate).card ≤ 8 := by
  unfold tables
  iterate 3
    apply (Finset.card_insert_le _ _).trans
    apply Nat.add_le_add_right
  exact T.card_keys ..

theorem narrow (hg : Processor.arity gate = issueWidth P S T z h.vpos Δ R r)
    (t : Table F) (ht : t ∈ tables h Δ gate) : Processor.arity t ≤ arity P S T z h.vpos Δ R r := by
  simp only [tables, Finset.mem_insert] at ht
  unfold arity
  rcases ht with rfl | rfl | rfl | ht
  · rw [hg]; omega
  · simp only [Snapshot.sweepTable, Processor.arity, weightTable, Assembly.lookup, wd_word, Format.width_addr]
    omega
  · simp only [Template.markTable, Processor.arity, weightTable, Assembly.lookup, wd_word, markWidth]
    omega
  · have := T.keys_width _ _ _ _ _ _ _ ht
    omega

variable (P Δ d)

private theorem raise {n k K : ℕ} (hn : 2 ≤ n) (hk : k ≤ K) : n ^ k ≤ n ^ K :=
  Nat.pow_le_pow_right (by omega) hk

theorem rule_of_bounds (hΔ : 3 ≤ Δ)
    (hwidth : Case.Short (fun i : Case F P.b d => arity P i.S i.T i.v i.h.vpos Δ i.R i.r))
    (hsize : Case.Cost (fun i : Case F P.b d => totalCost P i.S i.T i.v i.h.vpos Δ i.R i.r)) :
    ∃ d' K, 0 < K ∧ Phase F Δ (Δ ^ degreePower) d d' P.b K P.ratio 1 := by
  obtain ⟨j₁, h₁⟩ := (added_bound P Δ d).bound
  obtain ⟨j₂, h₂⟩ := (spans_bound P Δ d).bound
  obtain ⟨j₃, h₃⟩ := (meter_bound P Δ d).bound
  obtain ⟨j₄, h₄⟩ := bits_bound P Δ d
  obtain ⟨j₅, h₅⟩ := hwidth.bound
  obtain ⟨j₆, h₆⟩ := hsize
  let K := 8 + (Δ + 1) * 2 + gain Δ + 2 ^ (k Δ) + (d + 1) + j₁ + j₂ + j₃ + j₄ + j₅ + j₆
  have hk : 0 < 2 ^ (k Δ) := by positivity
  have hk₈ : 8 ≤ K := by unfold K; omega
  refine ⟨maxDegree Δ d, K, by omega, ?_⟩
  intro x y S T R w r u z σ h
  have eq := h.units
  subst u
  let i : Case F P.b d := ⟨x, y, S, T, R, w, r, P.b * z, z, K, σ, h⟩
  have raised {n l : ℕ} (hn : 2 ≤ n) (hl : l ≤ K) : n ^ l ≤ n ^ K := raise hn hl
  have ht := (h₁ i).trans (raised i.rate_two (by unfold K; omega))
  obtain ⟨gate, hw, he⟩ := controller h hΔ (by unfold K; omega) (by unfold K; omega) ht
    (by unfold K; omega) (by unfold K; omega)
  let U := next P S T z h.vpos Δ R (T.scheme.h - r)
  refine ⟨⟨U.sweep, Nat.sub_add_cancel h.group, Nat.le_add_right .., ?_, child_degree P Δ d i,
    h.core, rfl, ?_, ?_, ?_, tables h Δ gate, ?_, ?_, scale h Δ, totalCost P S T z h.vpos Δ R r, ?_, he⟩⟩
  · change T.scheme.m + (T.scheme.h - (T.scheme.h - r) + 1) ≤ _
    rw [Nat.sub_sub_self h.group]
    omega
  · exact (h₂ i).trans (raised i.base_two (by unfold K; omega))
  · exact (h₃ i).trans (raised i.base_two (by unfold K; omega))
  · exact (h₄ i).trans (Nat.mul_le_mul_left _ (raised i.rate_two (by unfold K; omega)))
  · exact (few h gate).trans (hk₈.trans (Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_left i.short_two K)))
  · intro g hg
    exact (narrow h gate hw g hg).trans ((h₅ i).trans (raised i.short_two (by unfold K; omega)))
  · exact (h₆ i).trans (Nat.add_le_add
      (Nat.mul_le_mul_left _ (raised i.long_two (by unfold K; omega)))
      (Nat.mul_le_mul_left _ (raised i.short_two (by unfold K; omega))))

end Unification.OmegaNetworks.BatchDescent.Beat
end
