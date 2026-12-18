-- SPDX-License-Identifier: Apache-2.0
-- Adapted to the local network namespace and list estimates.
import Unification.OmegaNetworks.HardBeat
import Unification.OmegaNetworks.HardPorts
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! # The common template and label capacity for a reset -/

noncomputable section
namespace Unification.OmegaNetworks.BatchDescent.Restore

open Packing Assembly Assembly.History
variable {F : Type} [Field F] [Fintype F] {x y : Wire} {Y l : ℕ} (P : Rotor F Y l)
    (S : Setup F x y) (T : Template F) (u Δ t : ℕ) (R : Budget) (a : ℕ)

def gain := 89 * 2 ^ t
def e := Nat.clog 2 (gain t * R.load)
def c := Nat.clog 2 (2 ^ S.discount * (gain t * R.load) * S.U + 1)

abbrev meter := Template.Meter.bounded (c S t R) 1 (1 / (2 : ℝ) ^ S.discount)
abbrev cap := Reset.overhead T.scheme (e t R) + R.tag * (2 ^ S.discount * (gain t * R.load))
abbrev book := Reset.Book.make T.scheme u (e t R) (cap S T t R) T.order {S.U}
abbrev next := T.reset P Δ (degreeBound S T Δ) a (book S T u t R) (meter S t R)
abbrev added (Y : ℕ) := (Post.headerFmt (Reset.Child.width (degreeBound S T Δ) Y T.full) (e t R)
    (Reset.Book.lenBits {S.U})).width + Reset.overhead T.scheme (e t R)

end Unification.OmegaNetworks.BatchDescent.Restore
end

/-! # Electing a valid reset uniformly over a batch -/

noncomputable section
namespace Unification.OmegaNetworks.BatchDescent.Restore
open Packing Assembly
open scoped Classical

def tolerance (Δ Y : ℕ) : ℝ := 1 / ((Detour.steps (terminalWidth Δ Y) : ℝ) + 1)

structure Slice (Δ Y l t : ℕ) : Prop where
  enough : 4 * coreBins Δ ≤ Y
  space : Y ^ 2 * l ≤ 2 ^ t
  small : 144 * resetWeight t / (2 : ℝ) ^ t + 4 * (Template.Encodes.margin Δ : ℝ) ^ 2 / (2 : ℝ) ^ t ≤ tolerance Δ Y
  core : 3 ≤ Δ

theorem exists_slice (Δ Y l : ℕ) (he : 4 * coreBins Δ ≤ Y) (hd : 3 ≤ Δ) : ∃ t, Slice Δ Y l t := by
  obtain ⟨t, ht, hs⟩ := small_resetWeight (Template.Encodes.margin Δ) (tolerance Δ Y)
    (by unfold tolerance; positivity) (Nat.clog 2 (Y ^ 2 * l))
  exact ⟨t, he, (Nat.clog_le_iff_le_pow (by decide)).mp ht, hs, hd⟩

variable {F : Type} [Field F] {x y : Wire}

def indices (S : Setup F x y) (r : ℕ) (R : Budget) (Δ : ℕ) :=
  Phase.base S r R + 4 * (Template.Encodes.margin Δ) ^ 2

variable {S : Setup F x y} {T : Template F} {R : Budget}
  {w r u d K Δ Y l t : ℕ} {σ : ℝ} (h : Phase.Input S T R w r 1 u u d K σ)
  (s : Slice Δ Y l t) (hk : 2 ^ t ≤ K) (q : (frame S T u Δ R).state)

local notation "a" => (T.scheme.h - r)
local notation "D" => degreeBound S T Δ
local notation "W" => ((2 : ℝ) ^ t * (R.load * S.z : ℕ))
local notation "g" => Template.Encodes.margin Δ
local notation "b" => indices S r R Δ

include h in
omit [Field F] in
private theorem capacity : 0 < W := by
  have := h.vpos.trans_le h.load
  positivity

include h in
omit [Field F] in
private theorem normalized (v : ℝ) (hv : v ≤ (R.load * S.z : ℕ)) : v / W ≤ 1 / (2 : ℝ) ^ t := by
  rw [div_le_div_iff₀ (capacity h) (by positivity), one_mul, mul_comm v]
  exact mul_le_mul_of_nonneg_left hv (by positivity)

include h in
omit [Field F] in
theorem unit (_s : Slice Δ Y l t) : (u : ℝ) / W ≤ 1 / (2 : ℝ) ^ t := normalized h u (Nat.cast_le.mpr h.load)

include h in
theorem slack (_s : Slice Δ Y l t) (hk : 2 ^ t ≤ K) (q : (frame S T u Δ R).state) : W * (Fintype.card q.val.G.V * 2 ^ a : ℕ) ≤ σ := by
  have hv : Fintype.card q.val.G.V ≤ 2 ^ T.scheme.m := by
    simpa using Fintype.card_le_of_injective _ q.val.encodes.post.host.injective
  apply le_of_mul_le_mul_right _ (show (0 : ℝ) < 2 ^ r by positivity)
  apply le_trans _ h.slack
  push_cast
  rw [mul_assoc, mul_assoc (Fintype.card q.val.G.V : ℝ), ← pow_add, Nat.sub_add_cancel h.group, pow_add]
  gcongr
  · exact_mod_cast hk
  · exact_mod_cast hv

include h in
omit [Field F] in
private theorem limits :
    4 * g ^ 2 < 2 ^ b ∧ 6 * 2 ^ T.scheme.h < 2 ^ b ∧ R.load * S.z * 2 ^ S.discount < 2 ^ b := by
  have hbase : 3 + S.h + Nat.clog 2 (1 + S.U) + S.discount + R.load ≤ b := by
    unfold indices Phase.base
    have := Nat.two_pow_pos r
    have := Nat.lt_two_pow_self (n := S.discount)
    omega
  refine ⟨(Nat.le_add_left ..).trans_lt (Nat.lt_two_pow_self (n := b)), ?_, ?_⟩
  · calc
      _ < 2 ^ 3 * 2 ^ T.scheme.h := Nat.mul_lt_mul_of_pos_right (by decide) (by positivity)
      _ = 2 ^ (3 + T.scheme.h) := (pow_add ..).symm
      _ ≤ _ := Nat.pow_le_pow_right (by decide) (by have := h.height; omega)
  · have hz := (Nat.le_of_dvd h.vpos h.divides).trans h.ceiling
    have hz' : S.z ≤ 2 ^ Nat.clog 2 (1 + S.U) :=
      (hz.trans (Nat.le_add_left ..)).trans (Nat.le_pow_clog (by decide) _)
    calc
      _ < 2 ^ R.load * S.z * 2 ^ S.discount := by gcongr; exact h.zpos; exact Nat.lt_two_pow_self
      _ ≤ 2 ^ R.load * 2 ^ Nat.clog 2 (1 + S.U) * 2 ^ S.discount := by gcongr
      _ = 2 ^ (R.load + Nat.clog 2 (1 + S.U) + S.discount) := by rw [pow_add, pow_add]
      _ ≤ _ := Nat.pow_le_pow_right (by decide) (by omega)

include h in
private theorem integer (v : q.val.G.V) (i : Cell T.scheme.h) :
    ∃ n : Coloring.B b, q.val.G.load v i * (2 ^ S.discount : ℕ) = n.val := by
  let G := q.val.G
  let c := (v, i)
  have hm : G.mass ≤ S.fringe.cap := by
    have hp := q.property.mass
    have := h.width
    exact_mod_cast (show (G.mass : ℝ) ≤ S.cap by linarith only [hp, h.history, this])
  let z := ∑ j, if G.park j = c then 1 else 0
  have hp : push G.park S.fringe.charge c = (z : ℝ) := by
    simp only [z, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero, push]
    rfl
  let n := (G.tetherLoad c + degree G.pair c * u + z) * 2 ^ S.discount + G.past c
  have he : G.load v i * (2 ^ S.discount : ℕ) = (n : ℝ) := by
    rw [HostNet.load, hp, HostNet.rate, ite_eq_left hm]
    change (_ + 1 * (z : ℝ) + (1 / (2 : ℝ) ^ S.discount) * G.past c) * _ = _
    simp only [n, c, Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, one_mul]
    field_simp
  have hn : n ≤ R.load * S.z * 2 ^ S.discount := by
    apply (Nat.cast_le (α := ℝ)).mp
    rw [← he, Nat.cast_mul, Nat.cast_mul]
    exact mul_le_mul_of_nonneg_right (q.property.bounded.2.2 v i) (Nat.cast_nonneg _)
  exact ⟨⟨n, hn.trans_lt (limits h).2.2⟩, he⟩

include h s hk in
theorem ok : Template.Encodes.Fits (G := q.val.G) a t Δ D g (2 ^ S.discount)
    (Nat.clog 2 (T.scheme.h + 1)) b W (tolerance Δ Y) where
  corePos := by have := s.core; omega
  full := (Nat.le_add_right ..).trans (Nat.le_add_right ..)
  late _ := by
    have he : 2 ^ S.h ≤ 2 * D := by
      unfold degreeBound
      have := Nat.two_pow_pos T.scheme.m
      have := Nat.two_pow_pos S.h
      omega
    have ht := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
      (he.trans (Nat.le_pow_clog (by decide) _))
    have := h.height
    omega
  gap := by
    have := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp (hk.trans h.room)
    have := h.group
    omega
  depth := Nat.le_pow_clog (by decide : 1 < 2) _
  integer := integer h q
  denominator := Nat.two_pow_pos _
  width := h.vpos
  margin := by unfold Template.Encodes.margin; have := s.core; positivity
  widthLimit := (limits h).1
  weightLimit := (limits h).2.1
  capacity := capacity h
  bound v i := normalized h _ (by rw [Nat.cast_mul]; exact q.property.bounded.2.2 v i)
  cdeg := q.property.bounded.1
  ndeg := q.property.bounded.2.1
  small := s.small

abbrev poll := q.val.encodes.elected (ok h s hk q) s.enough s.space (unit h s)

theorem fits (P : Rotor F Y l) {c : ℝ} (hc : 1 ≤ c) (cost : (Fintype.card P.E : ℝ) ≤ c * Y * l) :
    (poll h s hk q).Fits P c where
  upper := (ok h s hk q).full
  full := q.property.bounded.2.1
  nonneg := zero_le_one.trans hc
  cost := cost
  small := by
    change (Detour.steps (terminalWidth Δ Y) : ℝ) * tolerance Δ Y ≤ 1
    unfold tolerance
    rw [mul_one_div, div_le_one (by positivity)]
    exact le_add_of_nonneg_right zero_le_one

end Unification.OmegaNetworks.BatchDescent.Restore
end

/-!
# Budgeting a common permutation of old blocks

The permutation table itself is computed once, then broadcast.
The work quadratic in the number of block indices fits in the
host budget. Per host the circuit is linear in the number of indices.
-/

noncomputable section
namespace Unification.OmegaNetworks.BatchDescent.Restore

open Assembly Phase Phase.Case Coloring

variable {F : Type} [Field F] {d : ℕ}
local notation "I" => Case F 1 d

theorem height_short : Short (fun i : I => i.height) :=
  levels.rate.short.mono fun i => i.h.height

theorem four_heights (i : I) : 4 * i.height ≤ i.m := by
  have ha : i.S.h ≤ i.base := by
    unfold Case.base Phase.base
    have := Nat.zero_le (2 ^ i.r)
    have := Nat.zero_le (2 ^ i.S.discount)
    omega
  have hb := (((i.h.height.trans ha).trans i.base_rate).trans i.rate_short).trans
    ((Nat.le_self_pow i.h.positive.ne' i.short).trans i.h.small)
  have hc := i.h.lower
  unfold Case.height Case.m
  omega

theorem data_short : Short (fun i : I => (History.Reset.Tile.data i.T).width) := by
  simpa only [History.Reset.Tile.data, Format.width_pair, Format.width_addr] using
    (Case.bits.add counters : Short (fun i : I => _))

theorem application (h m : ℕ) (A : Format) (hh : h ≤ m) :
    Mixing.applyCost h A m ≤
      2 ^ (m + h) * (100 * (1 + h + A.width) ^ 2 + (100 + (h + A.width)) ^ 8) := by
  let M := 2 ^ m
  let H := 2 ^ h
  let a := A.width
  let p := (100 + (h + a)) ^ 8
  have hM : 0 < M := by unfold M; positivity
  have hH : 0 < H := by unfold H; positivity
  have hm : H ≤ M := Nat.pow_le_pow_right (by decide) hh
  change h + Install.localCost h * (H * h) + (Mixing.Data h A m).width + (Perm h).width +
    (Mixing.Data h A m).width + 2 * (Format.vec m (.pair (.vec h A) (Perm h))).width +
    M * (H * p) + 3 * (Mixing.Data h A m).width ≤ _
  simp only [Mixing.Data, Perm, Format.width_vec, Format.width_pair, Format.width_addr, Install.localCost,
    pow_add, pow_one]
  change h + (2 * h + 8 * (H * 2)) * (H * h) + M * (H * a) + H * h + M * (H * a) + 2 * (M * (H * a + H * h)) +
    M * (H * p) + 3 * (M * (H * a)) ≤ M * H * (100 * (1 + h + a) ^ 2 + p)
  have h₁ := Nat.le_mul_of_pos_left (H * h) hM
  have h₂ := Nat.le_mul_of_pos_left (H * h * h) hM
  have h₃ := Nat.mul_le_mul_right (H * h) hm
  have h₄ := Nat.le_mul_of_pos_left h hH
  ring_nf at h₁ h₂ h₃ h₄ ⊢
  omega

theorem apply_bound (d : ℕ) : Cost (fun i : Case F 1 d =>
    Mixing.applyCost i.height (History.Reset.Tile.data i.T) i.m) := by
  let w (i : Case F 1 d) := (History.Reset.Tile.data i.T).width
  have a : Short (fun i : Case F 1 d => 100 * (1 + i.height + w i) ^ 2 + (100 + (i.height + w i)) ^ 8) :=
    ((short_const 100).mul ((((short_const 1).add height_short).add data_short).pow 2)).add
      (((short_const 100).add (height_short.add data_short)).pow 8)
  exact (Mixed.short Case.m a).mono (fun i => application _ _ _ (by have := four_heights i; omega))

end Unification.OmegaNetworks.BatchDescent.Restore
end

/-!
# Electing a mixer

All pairwise tests of block indices take place on a single aggregated
array. There are fewer such pairs than host addresses. The only
arithmetic repeated at every block operates on short words.
-/

noncomputable section
namespace Unification.OmegaNetworks.BatchDescent.Restore
open Assembly Phase Phase.Case Coloring

variable {F : Type} [Field F] {d : ℕ}
local notation "I" => Case F 1 d
variable {g e k s : Case F 1 d → ℕ}

private theorem once (hg : Long g) : Cost (fun i : I => 2 ^ i.height * g i) :=
  (Mixed.long Case.m hg).mono fun i : I => Nat.mul_le_mul_right _
    (Nat.pow_le_pow_right (by decide) (by have := four_heights i; omega))

private theorem twice (hg : Long g) : Cost (fun i : I => 2 ^ i.height * (2 ^ i.height * g i)) := by
  refine (Mixed.long Case.m hg).mono fun i : I => ?_
  rw [← mul_assoc, ← pow_add]
  exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) (by have := four_heights i; omega))

private theorem precision (hg : Short g) : Short (fun i : I => Mixing.precision i.height (g i)) :=
  ((short_const 2).mul (height_short.add hg)).add (short_const 1)

variable (he : Short (fun i : Case F 1 d => 2 ^ (e i))) (hk : Short (fun i : Case F 1 d => 2 ^ (k i))) (hg : Short g)

include he hk hg in
theorem mixer_arity (hs : Short s) :
    Short (fun i : I => Mixing.arity (e i) i.height (k i) (s i) (g i)) := by
  have h₁ := (short_const 4).mul (precision hg)
  have h₂ := hs.add (he.mul hg)
  have h₃ := ((short_const 2).add hk.of_exp).add (hk.mul hg)
  refine (h₁.add (h₂.add h₃)).mono fun i : I => ?_
  unfold Mixing.arity
  omega

include hk hg in
private theorem row : Phase.Case.Row (fun i : I => Mixing.rowCost i.height (k i) (g i)) := by
  let p := precision hg
  let a := height_short (F := F) (d := d)
  let x (j) := short_const (F := F) (b := 1) (d := d) j
  have hcorr : Phase.Case.Row (fun i : I => Mixing.corrCost i.height (g i)) :=
    Short.blocks ((((x 1).add hg).add p).add ((((x 2).mul a).add (x 3)).mul
      ((x 1).add ((x 4).mul p))) |>.add (((x 1).add p).add p))
  have small := Long.row (Short.long (hk.mul hg))
  have hp : Phase.Case.Row (fun i : I => Mixing.pairCost i.height (k i) (Mixing.precision i.height (g i)) (g i)) := by
    refine (((p.blocks.add small).add (((Short.blocks (p.add hg)).left hk).scale 2))).mono fun i : I => ?_
    simp only [Mixing.pairCost, pow_add, mul_assoc]
    exact le_rfl
  have hword := p.add hg
  have last := (Short.blocks (((x 1).add hword).add hword)).left hk
  refine (((hcorr.add (small.scale 4)).add (hp.scale 4)).add last).mono fun i : I => ?_
  simp only [Mixing.rowCost, Mixing.wordLength, pow_add, mul_assoc]
  exact le_rfl

include he hk hg in
private theorem test : Cost (fun i : I => Mixing.testCost (i.m + e i) (k i + i.height) (g i) i.height) := by
  let M := hosts.add (Short.long he.of_exp)
  let l := (hg.long.add M)
  let c (n) := short_const (F := F) (b := 1) (d := d) n
  have hc : Cost (fun i : I => Mixing.collectCost (i.m + e i) (k i + i.height) (g i)) := by
    have a := ((c 3).mul hg).add (((c 100).add hg).pow 5)
    refine ((Short.blocks a).expand he |>.left hk).mono fun i : I => ?_
    unfold Mixing.collectCost
    rw [pow_add]
    exact le_of_eq (by ac_rfl)
  have hm : Cost (fun i : I => Mixing.maskCost (k i + i.height) i.height (g i + (i.m + e i))) := by
    refine (((once l).left hk).add (((twice l).left hk).scale (Install.localCost 1))).mono fun i : I => ?_
    unfold Mixing.maskCost
    rw [pow_add]
    exact le_of_eq (by ac_rfl)
  let t := height_short (F := F) (d := d)
  have h₁ := (twice (((long_const 100).add l).pow 5)).left hk
  have h₂ := once (((long_const 100).add (t.long.add (l.add (Short.long (hk.of_exp.add t))))).pow 42)
  refine ((hc.add hm).add (h₁.add h₂)).mono fun i : I => ?_
  unfold Mixing.testCost
  rw [mul_add, pow_add]
  exact le_of_eq (by ac_rfl)

include he hk hg in
theorem mixer_cost : Cost (fun i : I => Mixing.cost (i.m + e i) i.height (k i) (g i)) :=
  ((row hk hg).expand he).add ((test he hk ((precision hg).add hg)).scale 4)

include he hk hg in
theorem mixer_extract (hs : Short s) :
    Cost (fun i : I => Mixing.extractionCost i.m (e i) i.height (k i) (s i) (g i)) := by
  let a := (short_const 1).add (mixer_arity he hk hg hs)
  have hd := Long.row (Short.long (hk.mul hg))
  have h₁ := ((he.long.row.add ((short_const 1).blocks)).mul a)
  have h₂ := ((hd.left he).add (Short.blocks (he.mul hg)))
  have h₃ := Phase.Case.Row.expand (hg.blocks.add hd) he
  refine ((Phase.Case.Row.hosts h₁).add (((Phase.Case.Row.hosts h₂).add (h₃.scale 2)).scale 4)).mono fun i : I => ?_
  change _ + 4 * ((Format.vec i.m (.pair (Mixing.Matrix (e i) (k i) (g i))
    (Mixing.Matrix i.height (e i) (g i)))).width + 2 * (Mixing.Rows _ _ _ _).width) ≤ _
  simp only [Mixing.Matrix, Mixing.Rows, Mixing.Input, Mixing.Num, Format.width_vec, Format.width_pair,
    Format.width_addr, mul_one]
  exact le_rfl

end Unification.OmegaNetworks.BatchDescent.Restore
end

/-!
# A sequence of encoded phases

The bound on elementary coefficients stays fixed across concatenation.
The rate and additive loss compose affinely. Separate limits keep long
addresses out of the polynomial charged at every block.
-/

noncomputable section
namespace Unification.OmegaNetworks.BatchDescent
open Assembly Packing

variable {F : Type} [Field F] {x y : Wire}

/-- The indices are incoming and outgoing core degrees and neighbor
widths, subdivision, step count, and the two affine coefficients. -/
inductive Sequence (F : Type) [Field F] (K : ℕ) :
    ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℝ → ℝ → Prop
  | one {Δ Δ' d d' b k ρ C} : Phase F Δ Δ' d d' b k ρ C →
      0 < b → 0 < k → k ≤ K → 0 ≤ ρ → 0 ≤ C → 4 + ρ + C ≤ K →
      Sequence F K Δ Δ' d d' b 1 ρ C
  | comp {Δ Δ' Δ'' d d' d'' b b' n n' ρ ρ' C C'} :
      Sequence F K Δ Δ' d d' b n ρ C → Sequence F K Δ' Δ'' d' d'' b' n' ρ' C' →
      Sequence F K Δ Δ'' d d'' (b * b') (n + n') (ρ' * ρ) (ρ' * C + C')
  | relax {Δ Δ' Δ'' d d' d'' b n ρ ρ' C C'} :
      Sequence F K Δ Δ' d d' b n ρ C → Δ' ≤ Δ'' → d' ≤ d'' → ρ ≤ ρ' → C ≤ C' →
      Sequence F K Δ Δ'' d d'' b n ρ' C'

structure Limits where
  m : ℕ
  steps : ℕ
  w : ℕ
  r : ℕ
  K : ℕ
  A : ℕ
  start : Budget
  σ : ℝ

namespace Limits
variable (L : Limits)
def extra := (3 * L.A ^ L.K) ^ L.K
def maxTag := L.start.tag + L.steps * L.extra
def code := (1 + L.maxTag) * L.extra
def small := 4 * L.A ^ L.K + L.code + L.maxTag
def host := L.m + L.steps * (L.r + L.K)
def seats (h : ℕ) := L.m + h + L.steps * L.K
def cost (h : ℕ) :=
  2 ^ L.host * (100 + L.w + L.small) ^ L.K + 2 ^ (L.seats h) * L.small ^ L.K
end Limits

variable (S : Setup F x y) (L : Limits)

/-- Uniform headroom, established once for the whole sequence. -/
structure Enough : Prop where
  trivalent : S.G.Trivalent
  zpos : 0 < S.z
  names : S.e ≤ 3 * L.w
  positive : 0 < L.K
  height : L.steps * L.r ≤ S.h
  room : L.K ≤ 2 ^ L.r
  lower : L.w ≤ L.m
  upper : L.host + L.K * (S.h + 1) ≤ 2 * L.w
  basic : 100 + 2 ^ L.r + S.h + Nat.clog 2 (1 + S.U) + 2 ^ S.discount +
    L.K ^ L.steps * L.start.load + S.d ≤ L.A
  logarithm : Nat.clog 2 (1 + L.code) ≤ L.A ^ L.K
  labels : L.small ^ L.K ≤ L.w / 4
  origins : 3 * (L.K ^ L.steps * L.start.reach) ≤ S.d
  history : (L.K ^ L.steps : ℕ) * (L.start.mass + L.start.width + (S.fringe.Z + L.σ)) ≤ S.cap
  slack : ((L.K * (L.K ^ L.steps * L.start.load * S.z) * 2 ^ (L.seats S.h) : ℕ) : ℝ) ≤ L.σ * (2 : ℝ) ^ L.r

/-- Invariants after exactly `i` elementary steps. -/
structure Inside (T : Template F) (P : Budget) (u d i : ℕ) : Prop where
  height : T.scheme.h + i * L.r = S.h
  lower : L.w ≤ T.scheme.m
  upper : T.scheme.m ≤ L.m + i * (L.r + L.K)
  degree : T.scheme.d ≤ d
  core : T.full = false
  single : T.scheme.k = 0
  spans : 2 ^ T.scheme.e ≤ L.A ^ L.K
  counters : T.count ≤ L.A ^ L.K
  bits : T.scheme.ℓ ≤ L.code
  tag : P.tag ≤ L.start.tag + i * L.extra
  capacity : u ≤ P.load * S.z
  load : P.load ≤ L.K ^ i * L.start.load
  reach : 0 < P.reach
  origins : P.reach ≤ L.K ^ i * L.start.reach
  width : 0 ≤ P.width
  mass : 0 ≤ P.mass
  potential : P.mass + P.width + (S.fringe.Z + L.σ) ≤
    (L.K ^ i : ℕ) * (L.start.mass + L.start.width + (S.fringe.Z + L.σ))

structure Completion (T : Template F) (P : Budget) (u v Δ Δ' d' i n : ℕ) (ρ C : ℝ) where
  next : Template F
  budget : Budget
  inside : Inside S L next budget v d' (i + n)
  width : budget.width ≤ ρ * P.width + C * (S.fringe.Z + L.σ)
  labels : Finset (Table F)
  few : labels.card ≤ n * L.small ^ L.K
  small : ∀ k ∈ labels, Processor.arity k ≤ L.small ^ L.K
  scale : ℕ
  size : ℕ
  cost : size ≤ n * L.cost S.h
  transfer : Transforms F scale (Allowed F L.w ∪ (labels : Set (Table F)))
    (frame S T u Δ P) (frame S next v Δ' budget) size

end Unification.OmegaNetworks.BatchDescent
end

/-!
# Choosing one repeatable block of encoded phases

Use the same gadget, subdivision and reset rotor for the quantitative
reduction and for the encoded sequence. The neighbor allowance after
reset is chosen before fixing the incoming allowance.
-/

noncomputable section
namespace Unification.OmegaNetworks.BatchDescent

open Packing

def SubroundRule (F : Type) [Field F] : Prop :=
  ∀ (P : Gadget F) Δ, 3 ≤ Δ → ∀ d, ∃ d' K, 0 < K ∧
    Phase F Δ (Δ ^ degreePower) d d' P.b K P.ratio 1

def ResetRule (F : Type) [Field F] : Prop :=
  ∀ (y w Δ : ℕ) (R : Rotor F (2 ^ y) w) (c : ℝ), 0 < w → 3 ≤ Δ → 4 * coreBins Δ ≤ 2 ^ y →
    1 ≤ c → (Fintype.card R.E : ℝ) ≤ c * (2 : ℝ) ^ y * w →
    ∃ d', ∀ d, ∃ K, 0 < K ∧ Phase F Δ 3 d d' 1 K (2 * resetWidth c w) (2 * resetWidth c w)

variable {F : Type} [Field F]
namespace Sequence

variable {Δ Δ' d d' b n K K' : ℕ} {ρ C : ℝ}

theorem enlarge (q : Sequence F K Δ Δ' d d' b n ρ C) (hk : K ≤ K') :
    Sequence F K' Δ Δ' d d' b n ρ C := by
  induction q with
  | one g hb hp hu hρ hc hm => exact .one g hb hp (hu.trans hk) hρ hc (hm.trans (Nat.cast_le.mpr hk))
  | comp _ _ ih ih' => exact ih.comp ih'
  | relax _ hΔ hd hρ hc ih => exact ih.relax hΔ hd hρ hc

private theorem single {k : ℕ} (q : Phase F Δ Δ' d d' b k ρ C) (hb : 0 < b) (hk : 0 < k)
    (hρ : 0 ≤ ρ) (hc : 0 ≤ C) : ∃ K, Sequence F K Δ Δ' d d' b 1 ρ C :=
  ⟨max k ⌈4 + ρ + C⌉₊, .one q hb hk (le_max_left _ _) hρ hc
    ((Nat.le_ceil _).trans (Nat.cast_le.mpr (le_max_right _ _)))⟩

private theorem contractions (φ : SubroundRule F) (P : Gadget F) (Δ d : ℕ)
    (hΔ : 3 ≤ Δ) (t : ℕ) (ht : 0 < t) :
    ∃ d' K, Sequence F K Δ (Δ ^ (degreePower ^ t)) d d' (P.b ^ t) t (P.ratio ^ t) t := by
  have hp : 0 < degreePower := by decide
  have group (Δ d : ℕ) (hΔ : 3 ≤ Δ) :
      ∃ d' K, Sequence F K Δ (Δ ^ degreePower) d d' P.b 1 P.ratio 1 := by
    obtain ⟨d', k, hk, hq⟩ := φ P Δ hΔ d
    exact ⟨d', single hq P.pos hk P.ratio_bounds.1 zero_le_one⟩
  induction t, ht using Nat.le_induction with
  | base => simpa only [pow_one, Nat.cast_one] using group Δ d hΔ
  | succ t _ ih =>
    obtain ⟨e, K, p⟩ := ih
    obtain ⟨d', K', q⟩ := group (Δ ^ (degreePower ^ t)) e (hΔ.trans (Nat.le_self_pow (by positivity) _))
    refine ⟨d', max K K', ?_⟩
    have h := (p.enlarge (le_max_left K K')).comp (q.enlarge (le_max_right K K'))
    rw [← pow_mul Δ (degreePower ^ t) degreePower, ← pow_succ degreePower, ← pow_succ P.b,
      ← pow_succ' P.ratio] at h
    refine h.relax le_rfl le_rfl le_rfl ?_
    rw [Nat.cast_add, Nat.cast_one]
    exact add_le_add_left (mul_le_of_le_one_left (Nat.cast_nonneg _) P.ratio_bounds.2.le) _

private theorem iterate (p : Sequence F K Δ Δ d d b n (1 / 2) C) (hC : 0 ≤ C)
    (j : ℕ) (hj : 0 < j) : Sequence F K Δ Δ d d (b ^ j) (n * j) ((1 / 2) ^ j) (2 * C) := by
  induction j, hj using Nat.le_induction with
  | base =>
    simp only [Nat.succ_eq_add_one, Nat.zero_add, pow_one, mul_one]
    exact p.relax le_rfl le_rfl le_rfl (by linarith)
  | succ j _ ih =>
    rw [pow_succ b, Nat.mul_succ, pow_succ' (1 / 2 : ℝ)]
    exact (ih.comp p).relax le_rfl le_rfl le_rfl (by linarith)

end Sequence

theorem sequence_recipe (ht : ¬Tagged.Hard F) (hgroup : SubroundRule F) (hreset : ResetRule F) :
    ∃ (P : Recipe F) (K d : ℕ), 0 < K ∧ 3 ≤ d ∧ 4 ^ (P.n * (K + 2) + K + 2) ≤ P.H ∧
      ∀ j : ℕ, 0 < j → Sequence F K 8 8 d d (P.b ^ j) (P.n * j) ((1 / 2) ^ j) P.C := by
  obtain ⟨P⟩ := gadget_exists F
  obtain ⟨t, y, w, R, c, ht, hw, hc, hsize, en, hdecay⟩ :=
    choose_rotor (.inr ht) 8 degreePower P.ratio 250 P.ratio_bounds.1 P.ratio_bounds.2 (by norm_num)
  let D := 8 ^ (degreePower ^ t)
  have : 0 < degreePower := by decide
  have hD : 3 ≤ D := (show 3 ≤ 8 by decide).trans (Nat.le_self_pow (by positivity) _)
  have enough : 4 * coreBins D ≤ 2 ^ y := by simpa only [coreBins, mul_assoc] using en D le_rfl
  have hR : (Fintype.card R.E : ℝ) ≤ c * (2 : ℝ) ^ y * w :=
    (le_add_of_nonneg_left (Nat.cast_nonneg _)).trans hsize
  let r := 2 * resetWidth c w
  have hr : 0 ≤ r := by unfold r resetWidth; positivity
  have bound : r ≤ 250 * (1 + c + Nat.clog 2 w) := by
    unfold r resetWidth
    linarith [Nat.cast_nonneg (α := ℝ) (Nat.clog 2 w)]
  have decrease := (mul_le_mul_of_nonneg_right bound (pow_nonneg P.ratio_bounds.1 t)).trans hdecay
  let b := P.b ^ t * 1
  let n := t + 1
  let e := degreePower ^ t * (900 + 2 ^ y + 1)
  let C := r * t + r
  obtain ⟨X, g⟩ := Reduction.subrounds P 8 (by decide) t ht
  obtain ⟨Y, q⟩ := Reduction.reset R (by positivity) hw hD enough c (by linarith) (by simpa using hR)
  let H₀ := Reduction.fee X (P.ratio ^ t) t * Y
  have step : Reduction F 8 3 b n e H₀ (1 / 2) C :=
    ((g F).comp (q F)).relax le_rfl decrease le_rfl
  obtain ⟨d', reset⟩ := hreset y w D R c hw hD enough hc hR
  let d := max 3 d'
  obtain ⟨v, k, hg⟩ := Sequence.contractions hgroup P 8 d (by decide) t ht
  obtain ⟨k', hk, hq⟩ := reset v
  obtain ⟨l, hl⟩ := Sequence.single hq (by decide) hk hr hr
  let K := max k l + 1
  have seq : Sequence F K 8 8 d d b n (1 / 2) C :=
    ((hg.enlarge (show k ≤ K by unfold K; omega)).comp (hl.enlarge (by unfold K; omega))).relax
      (by decide) (le_max_right _ _) decrease le_rfl
  let H := max (Reduction.fee H₀ (1 / 2) C) (4 ^ (n * (K + 2) + K + 2))
  let recipe : Recipe F := ⟨b, n, e, H, 2 * C, fun j hj =>
    (step.iterate (by decide) (by unfold e; positivity) j hj).relax
      (Nat.pow_le_pow_left (le_max_left _ _) j) le_rfl le_rfl⟩
  exact ⟨recipe, K, d, by unfold K; omega, le_max_left _ _, le_max_right _ _, seq.iterate step.loss⟩

end Unification.OmegaNetworks.BatchDescent
end

/-! # Checking headroom at each phase boundary -/

noncomputable section
namespace Unification.OmegaNetworks.BatchDescent

open Assembly Packing

variable {F : Type} {x y : Wire} {S : Setup F x y} {T : Template F}
  {L : Limits} {P : Budget} {u d i k b v : ℕ}

theorem Enough.pos (H : Enough S L) : 0 < L.A := lt_of_lt_of_le (by positivity) H.basic

namespace Inside

variable (D : Inside S L T P u d i) (H : Enough S L) (h : i ≤ L.steps)
include D h

theorem hosts : T.scheme.m ≤ L.host :=
  D.upper.trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ h) _)

theorem seats : T.scheme.m + T.scheme.h ≤ L.seats S.h := by
  have ht := D.upper
  rw [mul_add] at ht
  have hh := D.height
  have hi := Nat.mul_le_mul_right L.K h
  unfold Limits.seats
  omega

theorem tags : P.tag ≤ L.maxTag :=
  D.tag.trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ h) _)

include H

theorem loads : P.load ≤ L.K ^ L.steps * L.start.load :=
  D.load.trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right H.positive h))

theorem base : Phase.base S L.r P ≤ L.A := by
  have := D.loads H h
  have := H.basic
  unfold Phase.base
  omega

theorem rate : Phase.rate S T L.r P ≤ 3 * L.A ^ L.K := by
  have ha := (D.base H h).trans (Nat.le_self_pow H.positive.ne' L.A)
  have hs := D.spans
  have ht := (Nat.clog_mono_right 2 (Nat.add_le_add_left D.bits 1)).trans H.logarithm
  unfold Phase.rate
  omega

theorem short : Phase.short S T L.r P ≤ L.small := by
  have := D.rate H h
  have := D.tags h
  have := D.bits
  have := D.counters
  unfold Phase.short Limits.small
  omega

omit h
theorem speed (hn : i + 1 ≤ L.steps) (k : ℕ) (hk : k ≤ L.K) :
    k * P.reach ≤ L.K ^ L.steps * L.start.reach := calc
  _ ≤ L.K * (L.K ^ i * L.start.reach) := Nat.mul_le_mul hk D.origins
  _ = L.K ^ (i + 1) * L.start.reach := by rw [pow_succ', mul_assoc]
  _ ≤ _ := Nat.mul_le_mul_right _ (Nat.pow_le_pow_right H.positive hn)

theorem charge (hn : i + 1 ≤ L.steps) (hσ : 0 ≤ L.σ) (hk : 2 ≤ L.K) :
    P.mass + 2 * P.width ≤ S.cap := by
  let Z := S.fringe.Z + L.σ
  let A := L.start.mass + L.start.width + Z
  have hZ : 0 ≤ Z := add_nonneg S.fringe.total_nonneg hσ
  have hp : P.mass + P.width + Z ≤ (L.K ^ i : ℕ) * A := D.potential
  have ha : 0 ≤ A := by
    have ht : (0 : ℝ) < (L.K ^ i : ℕ) := Nat.cast_pos.mpr (pow_pos H.positive _)
    exact nonneg_of_mul_nonneg_right ((add_nonneg (add_nonneg D.mass D.width) hZ).trans hp) ht
  calc
    _ ≤ (L.K : ℝ) * (P.mass + P.width + Z) := by
      have hK : (2 : ℝ) ≤ L.K := by exact_mod_cast hk
      nlinarith only [mul_le_mul_of_nonneg_right hK (add_nonneg (add_nonneg D.mass D.width) hZ), D.mass, hZ]
    _ ≤ (L.K : ℝ) * ((L.K ^ i : ℕ) * A) := mul_le_mul_of_nonneg_left hp (Nat.cast_nonneg _)
    _ = (L.K ^ (i + 1) : ℕ) * A := by rw [pow_succ', Nat.cast_mul, mul_assoc]
    _ ≤ (L.K ^ L.steps : ℕ) * A :=
      mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.pow_le_pow_right H.positive hn)) ha
    _ ≤ _ := H.history

theorem input (hσ : 0 ≤ L.σ) (hn : i + 1 ≤ L.steps) (hk : k ≤ L.K) (hK : 2 ≤ L.K) (hpos : 0 < k)
    (hu : u = b * v) (hv : 0 < v) (hd : S.z ∣ v) (hU : u ∣ S.U) (hU' : u ≤ S.U) :
    Phase.Input S T P L.w L.r b u v d k L.σ := by
  have hi : i ≤ L.steps := by omega
  refine ⟨H.trivalent, H.zpos, hv, hd, hu, hU, hU', D.capacity, ?_, by have := D.height; omega,
    hk.trans H.room, hpos, D.degree, D.core, D.single, H.names, D.lower, ?_, ?_, ?_, D.reach, D.width, D.mass,
    D.charge H hn hσ hK, ?_⟩
  · have ht := (Nat.mul_le_mul_right L.r hn).trans H.height
    have hh := D.height
    rw [Nat.succ_mul] at ht
    omega
  · exact (Nat.add_le_add (D.hosts hi) (Nat.mul_le_mul_right _ hk)).trans H.upper
  · have hs : 0 < L.small := by unfold Limits.small; have := H.pos; positivity
    exact ((Nat.pow_le_pow_left (D.short H hi) k).trans (Nat.pow_le_pow_right hs hk)).trans H.labels
  · exact (Nat.mul_le_mul_left 3 (D.speed H hn k hk)).trans H.origins
  · refine le_trans ?_ H.slack
    have hh := Nat.mul_le_mul (Nat.mul_le_mul hk (Nat.mul_le_mul_right S.z (D.loads H hi)))
      (Nat.pow_le_pow_right (by decide : 0 < 2) (D.seats hi))
    exact_mod_cast hh

end Inside
end Unification.OmegaNetworks.BatchDescent
end

/-! # Growth estimates for a single encoded phase -/

noncomputable section
namespace Unification.OmegaNetworks.BatchDescent
open Assembly Packing

variable {F : Type} [Field F] {x y : Wire} {S : Setup F x y} {T : Template F}
  {L : Limits} {P : Budget} {u d d' i k b v Δ Δ' : ℕ} {ρ C : ℝ}

private theorem exponent {a b i j : ℕ} (h : a ≤ b) (hb : 0 < b) (hk : i ≤ j) : a ^ i ≤ b ^ j :=
  (Nat.pow_le_pow_left h _).trans (Nat.pow_le_pow_right hb hk)

theorem Completion.one (D : Inside S L T P u d i) (H : Enough S L) (hσ : 0 ≤ L.σ)
    (hn : i + 1 ≤ L.steps) (hk : 0 < k) (hr : k ≤ L.K) (hv : v ≤ u)
    (hρ : 0 ≤ ρ) (hC : 0 ≤ C) (hl : 4 + ρ + C ≤ L.K)
    (q : Phase.Output S T P L.w L.r u v Δ Δ' d' k ρ C L.σ) :
    Nonempty (Completion S L T P u v Δ Δ' d' i 1 ρ C) := by
  have hi : i ≤ L.steps := by omega
  have hA := H.pos
  have hB := exponent (D.base H hi) hA hr
  have he : (Phase.rate S T L.r P) ^ k ≤ L.extra := exponent (D.rate H hi) (by positivity) hr
  have hs : (Phase.short S T L.r P) ^ k ≤ L.small ^ L.K :=
    exponent (D.short H hi) (by unfold Limits.small; positivity) hr
  have hz : 0 ≤ S.fringe.Z + L.σ := add_nonneg S.fringe.total_nonneg hσ
  let Q := Phase.after S T L.r P k ρ C L.σ
  have bound (a c : ℕ) (hb : a ≤ L.K ^ i * c) : k * a ≤ L.K ^ (i + 1) * c := by
    rw [pow_succ', mul_assoc]
    exact Nat.mul_le_mul hr hb
  have hp : Inside S L q.next Q v d' (i + 1) := by
    refine ⟨?_, D.lower.trans q.lower, ?_, q.degree, q.core, q.single,
      q.spans.trans hB, q.counters.trans hB, ?_, ?_, ?_, bound _ _ D.load,
      Nat.mul_pos hk D.reach, bound _ _ D.origins, ?_, ?_, ?_⟩
    · have := D.height
      have := q.height
      rw [Nat.succ_mul]
      omega
    · have := D.upper
      have := q.upper
      rw [Nat.succ_mul]
      omega
    · exact q.bits.trans (Nat.mul_le_mul (Nat.add_le_add_left (D.tags hi) 1) he)
    · change P.tag + _ ≤ _
      rw [Nat.succ_mul, ← Nat.add_assoc]
      exact Nat.add_le_add D.tag he
    · exact (hv.trans D.capacity).trans
        (Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_left _ hk))
    · exact add_nonneg (mul_nonneg hρ D.width) (mul_nonneg hC hz)
    · exact add_nonneg D.mass (mul_nonneg (by norm_num) D.width)
    · let Z := S.fringe.Z + L.σ
      change 0 ≤ Z at hz
      change (P.mass + 2 * P.width) + (ρ * P.width + C * Z) + Z ≤ _
      calc
        _ ≤ (4 + ρ + C) * (P.mass + P.width + Z) := by
          nlinarith only [D.mass, D.width, hz, mul_nonneg hρ D.mass, mul_nonneg hC D.mass,
            mul_nonneg hρ hz, mul_nonneg hC D.width]
        _ ≤ (L.K : ℝ) * ((L.K ^ i : ℕ) * (L.start.mass + L.start.width + Z)) :=
          mul_le_mul hl D.potential (add_nonneg (add_nonneg D.mass D.width) hz) (Nat.cast_nonneg _)
        _ = _ := by rw [pow_succ', Nat.cast_mul, mul_assoc]
  refine ⟨⟨q.next, Q, hp, le_rfl, q.labels, by simpa using q.few.trans hs,
    fun t ht => (q.small t ht).trans hs, q.scale, q.size, ?_, q.transfer⟩⟩
  rw [one_mul]
  refine q.cost.trans (Nat.add_le_add (Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) (D.hosts hi)) ?_)
    (Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) (D.seats hi)) hs))
  exact exponent (Nat.add_le_add_left (D.short H hi) _) (by omega) hr

end Unification.OmegaNetworks.BatchDescent
end

/-! # Composition of an encoded sequence with uniform budgets -/

noncomputable section
namespace Unification.OmegaNetworks.BatchDescent
open Assembly Packing
open scoped Classical

variable {F : Type} [Field F] {x y : Wire} {S : Setup F x y} {T : Template F}
  {L : Limits} {P : Budget} {u v w d d' d'' i k b n n' Δ Δ' Δ'' : ℕ} {ρ ρ' C C' : ℝ}

private theorem weaken {X : Assembly.Snapshot.{1} F S.input S.output}
    {A B : Snapshot.Data S T u → Prop} (h : ∀ i, A i → B i) {G : Set (Table F)}
    (ht : Transforms F k G X (Snapshot.restrict A) n) :
    Transforms F k G X (Snapshot.restrict B) n := by
  obtain ⟨f, hf, he⟩ := ht
  refine ⟨f, hf, fun s => ?_⟩
  obtain ⟨I, _, q, c, hw, hc⟩ := he s
  exact ⟨I, inferInstance, fun j => ⟨(q j).val, h _ (q j).property⟩, c, hw, hc⟩

private theorem Completion.relax (p : Completion S L T P u v Δ Δ' d' i n ρ C)
    (hd : d' ≤ d'') (hg : Δ' ≤ Δ'') (hρ : ρ ≤ ρ') (hc : C ≤ C')
    (hx : 0 ≤ P.width) (hs : 0 ≤ L.σ) :
    Nonempty (Completion S L T P u v Δ Δ'' d'' i n ρ' C') := by
  have hi : Inside S L p.next p.budget v d'' (i + n) :=
    { p.inside with degree := p.inside.degree.trans hd }
  have hZ := add_nonneg S.fringe.total_nonneg hs
  refine ⟨⟨p.next, p.budget, hi, p.width.trans (by gcongr), p.labels, p.few, p.small,
     p.scale, p.size, p.cost, ?_⟩⟩
  refine weaken ?_ p.transfer
  intro t ht
  exact { ht with bounded := ht.bounded.mono hg (by unfold degreeBound; omega) le_rfl }

private theorem Completion.chain (p : Completion S L T P u v Δ Δ' d' i n ρ C)
    (q : Completion S L p.next p.budget v w Δ' Δ'' d'' (i + n) n' ρ' C') (hp : 0 ≤ ρ') :
    Nonempty (Completion S L T P u w Δ Δ'' d'' i (n + n') (ρ' * ρ) (ρ' * C + C')) := by
  let A := p.labels ∪ q.labels
  let j := max p.scale q.scale
  have hi := q.inside
  rw [Nat.add_assoc] at hi
  refine ⟨⟨q.next, q.budget, hi, ?_, A, ?_, ?_, j, p.size + q.size, ?_, ?_⟩⟩
  · linarith only [q.width, mul_le_mul_of_nonneg_left p.width hp]
  · rw [add_mul]
    exact (Finset.card_union_le _ _).trans (Nat.add_le_add p.few q.few)
  · intro k hk
    exact (Finset.mem_union.mp hk).elim (p.small k) (q.small k)
  · rw [add_mul]
    exact Nat.add_le_add p.cost q.cost
  · have g := p.transfer.widen (v := j) (L' := Allowed F L.w ∪ ↑A)
      (le_max_left _ _) (fun _ h => h.imp_right (Finset.mem_union_left _))
    have g' := q.transfer.widen (v := j) (L' := Allowed F L.w ∪ ↑A)
      (le_max_right _ _) (fun _ h => h.imp_right (Finset.mem_union_right _))
    exact g.comp g'

private theorem Sequence.positive (q : Sequence F k Δ Δ' d d' b n ρ C) :
    0 < b ∧ 0 ≤ ρ := by
  induction q with
  | one _ hb _ _ hr _ _ => exact ⟨hb, hr⟩
  | comp _ _ ih ih' => exact ⟨Nat.mul_pos ih.1 ih'.1, mul_nonneg ih'.2 ih.2⟩
  | relax _ _ _ hr _ ih => exact ⟨ih.1, ih.2.trans hr⟩

theorem Sequence.run (q : Sequence F L.K Δ Δ' d d' b n ρ C)
    (H : Enough S L) (hσ : 0 ≤ L.σ) (t : Inside S L T P u d i) (hn : i + n ≤ L.steps)
    (hu : u = b * v) (hv : 0 < v) (hdiv : S.z ∣ v) (hU : u ∣ S.U) (hU' : u ≤ S.U) :
    Nonempty (Completion S L T P u v Δ Δ' d' i n ρ C) := by
  induction q generalizing T P u v i with
  | one q hb hp hr hρ hc hl =>
    have hk : 2 ≤ L.K := by exact_mod_cast (show (2 : ℝ) ≤ L.K by linarith)
    have h := t.input H hσ hn hr hk hp hu hv hdiv hU hU'
    obtain ⟨r⟩ := q _ _ _ _ _ _ _ _ h
    exact Completion.one t H hσ hn hp hr (by rw [hu]; exact Nat.le_mul_of_pos_left _ hb) hρ hc hl r
  | @comp Δ Δ' Δ'' d d' d'' b b' n n' ρ ρ' C C' p q ih ih' =>
    have hu' : u = b * (b' * v) := by rw [hu, mul_assoc]
    have hm : 0 < b' * v := Nat.mul_pos q.positive.1 hv
    have hmid : b' * v ≤ u := by rw [hu']; exact Nat.le_mul_of_pos_left _ p.positive.1
    have hd : b' * v ∣ u := by rw [hu']; exact dvd_mul_left _ _
    obtain ⟨a⟩ := ih t (by omega) hu' hm (hdiv.mul_left b') hU hU'
    obtain ⟨f⟩ := ih' a.inside (by omega) rfl hv hdiv (hd.trans hU) (hmid.trans hU')
    exact a.chain f q.positive.2
  | relax p hd hw hr hc ih =>
    obtain ⟨f⟩ := ih t hn hu hv hdiv hU hU'
    exact f.relax hw hd hr hc t.width hσ

end Unification.OmegaNetworks.BatchDescent
end

/-! # Unconditional realization of a wire-saving batch phase -/

noncomputable section
namespace Unification.OmegaNetworks.BatchDescent
open Beat Phase Phase.Case

theorem subroundRule (F : Type) [Field F] : SubroundRule F := by
  intro P Δ hd d
  apply rule_of_bounds P Δ d hd
  · exact (((prepareWidth_bound P d).add (markWidth_bound P d)).add
      (issueWidth_bound P Δ d)).add ((short_const 2).mul (next_bits P Δ d))
  · have h₁ := (((input_bound P d).scale 100).add (prepareCost_bound P d)).add (headedCost_bound P Δ d)
    exact (((h₁.add (secondCost_bound P Δ d)).add ((candidate_bound P d).scale 4)).add (sweepCost_bound P Δ d))

end Unification.OmegaNetworks.BatchDescent
end

/-! # Short neighbor and port indices for the initial host -/

noncomputable section
namespace Unification.OmegaNetworks.BatchDescent.Stack
open Coloring Assembly Packing Finset
open scoped Classical

variable {F : Type} {x y : Wire} (G : Diagram F x y) (m : ℕ)

structure Addresses where
  host : G.V × Bool ↪ B m
  link : ∀ v, ↥(adjacent G v) ↪ B 3
  localPort : ∀ v, G.Port v ↪ B 2

theorem addresses (ht : G.Trivalent) (hm : 2 * Fintype.card G.V ≤ 2 ^ m) :
    Nonempty (Addresses G m) := by
  obtain ⟨host⟩ : Nonempty (G.V × Bool ↪ B m) :=
    Function.Embedding.nonempty_of_card_le (by simpa [mul_comm] using hm)
  have link v : Nonempty (↥(adjacent G v) ↪ B 3) :=
    Function.Embedding.nonempty_of_card_le (by simpa using adj_size G ht v)
  have localPort v : Nonempty (G.Port v ↪ B 2) := by
    apply Function.Embedding.nonempty_of_card_le
    simpa [Diagram.Port, Diagram.arity] using (ht v).trans (by decide : 3 ≤ 4)
  exact ⟨⟨host, fun v => (link v).some, fun v => (localPort v).some⟩⟩

namespace Addresses
variable {G m} (A : Addresses G m)

/-- Padding names the host itself. The mask separates padding from
true self contacts. Initially the full and core lists coincide. -/
def get (i : B m) (j : B 3) : Option (B m) :=
  if h : ∃ v, A.host v = i then
    if g : ∃ w, A.link h.choose w = j then some (A.host g.choose.val) else none
  else none

def nav (i : B m) (j : B 3) := (A.get i j).getD i

def mask (i : B m) (j : B 3) : Bool × Bool := ((A.get i j).isSome, (A.get i j).isSome)

def index (v z : G.V × Bool) := if h : z ∈ adjacent G v then A.link v ⟨z, h⟩ else 0

theorem get_iff (i : B m) (j : B 3) (w : B m) :
    A.get i j = some w ↔ ∃ v, A.host v = i ∧ ∃ t : ↥(adjacent G v),
      A.link v t = j ∧ A.host t.val = w := by
  unfold get
  split
  · rename_i h
    split
    · rename_i g
      refine ⟨fun he => ⟨_, h.choose_spec, _, g.choose_spec, Option.some.inj he⟩, ?_⟩
      rintro ⟨v, hv, t, ht, hw⟩
      have := A.host.injective (hv.trans h.choose_spec.symm)
      subst v
      rw [(A.link _).injective (g.choose_spec.trans ht.symm), hw]
    · rename_i g
      refine iff_of_false (by simp) ?_
      rintro ⟨v, hv, t, ht, _⟩
      have := A.host.injective (hv.trans h.choose_spec.symm)
      subst v
      exact g ⟨t, ht⟩
  · rename_i h
    exact iff_of_false (by simp) fun ⟨v, hv, _⟩ => h ⟨v, hv⟩

theorem get_link {v z : G.V × Bool} (hz : z ∈ adjacent G v) :
    A.get (A.host v) (A.index v z) = some (A.host z) :=
  (A.get_iff ..).mpr ⟨v, rfl, ⟨z, hz⟩, by simp [index, hz], rfl⟩

theorem nav_link {v z : G.V × Bool} (hz : z ∈ adjacent G v) :
    A.nav (A.host v) (A.index v z) = A.host z := by simp [nav, A.get_link hz]

theorem closed (v : G.V × Bool) (j : B 3) : A.nav (A.host v) j ∈ Set.range A.host := by
  unfold nav
  cases h : A.get _ _ with
  | none => exact ⟨v, rfl⟩
  | some w =>
    obtain ⟨_, _, q, _, hq⟩ := (A.get_iff ..).mp h
    exact ⟨q.val, hq⟩

theorem mask_eq (v z : G.V × Bool) : z ∈ adjacent G v ↔
    ∃ j, A.nav (A.host v) j = A.host z ∧ (A.mask (A.host v) j).1 = true := by
  refine ⟨fun h => ⟨A.index v z, A.nav_link h, by simp [mask, A.get_link h]⟩, ?_⟩
  rintro ⟨j, hj, ht⟩
  obtain ⟨a, ha⟩ := Option.isSome_iff_exists.mp ht
  obtain ⟨u, hu, t, _, he⟩ := (A.get_iff ..).mp ha
  have := A.host.injective hu
  subst u
  simp only [nav, ha, Option.getD_some] at hj
  exact A.host.injective (he.trans hj) ▸ t.property

private theorem occupiedFromAddresses {i j w} (hw : A.nav i j = w) (hne : w ≠ i) :
    A.get i j = some w := by
  unfold nav at hw
  cases he : A.get i j with
  | none => rw [he] at hw; exact (hne hw.symm).elim
  | some _ => simpa [he] using hw

theorem unique {i a b} (hne : A.nav i a ≠ i) (h : A.nav i a = A.nav i b) : a = b := by
  obtain ⟨v, hv, t, ht, he⟩ := (A.get_iff ..).mp (A.occupiedFromAddresses rfl hne)
  obtain ⟨v', hv', t', ht', he'⟩ := (A.get_iff ..).mp (A.occupiedFromAddresses h.symm hne)
  have := A.host.injective (hv'.trans hv.symm)
  subst v'
  have : t = t' := Subtype.ext (A.host.injective (he.trans he'.symm))
  rw [← ht, ← ht', this]

theorem reciprocal (i : B m) (j : B 3) (h : A.nav i j ≠ i) :
    ∃! k, A.nav (A.nav i j) k = i := by
  obtain ⟨v, hv, t, _, he⟩ := (A.get_iff ..).mp (A.occupiedFromAddresses rfl h)
  have hk : A.nav (A.nav i j) (A.index t.val v) = i := by
    rw [← he, A.nav_link (adj_symm G _ _ t.property), hv]
  exact ⟨_, hk, fun k hm => A.unique (fun e => h (e.symm.trans hm)) (hm.trans hk.symm)⟩

end Addresses
end Unification.OmegaNetworks.BatchDescent.Stack
end

/-!
# A fixed palette for all initial stacks

A pattern stores one trivalent table and the short names of its
incident ports. Its dictionary entry evaluates the product across
the stack. The label length depends only on the ground field.
-/

noncomputable section
namespace Unification.OmegaNetworks.BatchDescent.Stack
open Coloring Assembly Packing Transcript
open scoped Classical

abbrev PortInfo := Bool × Option (B 3 × B 0 × B 2)
abbrev Atom (F : Type) := (B 2 → Option PortInfo) × ((B 2 → Bool) → F)

variable {F : Type} [Field F] {a b : Wire} {m h u : ℕ} {G : Diagram F a b}

def width (u : ℕ) (i : Option PortInfo) := if i.isSome then u else 0

def pattern (u : ℕ) (a : Atom F) : Pattern F 3 0 2 where
  width _ q := width u (a.1 q)
  direction _ q := ((a.1 q).map Prod.fst).getD false
  peer _ q := (a.1 q).bind Prod.snd
  value _ z := ∏ i : Fin u, a.2 fun q =>
    if h : i.val < width u (a.1 q) then z q ⟨i.val, h⟩ else false

namespace Addresses
variable (A : Addresses G m)

def stub (q : G.End) : B 2 :=
  A.localPort (G.portEquiv.symm q).1 (G.portEquiv.symm q).2

omit [Field F] in
@[simp] theorem stub_port (v : G.V) (t : G.Port v) :
    A.stub (G.portEquiv ⟨v, t⟩) = A.localPort v t :=
  congrArg (fun z : Σ i, G.Port i => A.localPort z.1 z.2) (G.portEquiv.symm_apply_apply ⟨v, t⟩)

def key (q : G.End) := (A.host (G.station q, false), A.stub q)

omit [Field F] in
theorem key_inj : Function.Injective A.key := by
  intro p q he
  obtain ⟨⟨v, i⟩, rfl⟩ := G.portEquiv.surjective p
  obtain ⟨⟨w, j⟩, rfl⟩ := G.portEquiv.surjective q
  simp only [key, Diagram.station_port, stub_port, Prod.mk.injEq, A.host.injective.eq_iff, and_true] at he
  obtain ⟨rfl, h⟩ := he
  rw [(A.localPort _).injective h]

def linkAt (q : G.End) : PortInfo :=
  (q.isRight, match q with
    | .inl (.inr e) => some (A.index (G.source e, false) (G.target e, false), 0, A.stub (.inr (.inr e)))
    | .inr (.inr e) => some (A.index (G.target e, false) (G.source e, false), 0, A.stub (.inl (.inr e)))
    | _ => none)

def atom (v : B m) : Atom F :=
  (fun i => Function.extend A.key (fun q => some (A.linkAt q)) (fun _ => none) (v, i),
    if h : ∃ z, A.host (z, false) = v then
      fun x => sample (G.table h.choose) (x ∘ A.localPort h.choose)
    else fun _ => 1)

theorem info (q : G.End) : (A.atom (A.key q).1).1 (A.key q).2 = some (A.linkAt q) :=
  A.key_inj.extend_apply (fun q => some (A.linkAt q)) (fun _ => none) q

theorem info_of (v : B m) (i : B 2) (hi : (A.atom v).1 i ≠ none) :
    ∃ q, A.key q = (v, i) := by
  by_contra h
  exact hi (Function.extend_apply' (fun q => some (A.linkAt q)) (fun _ => none) _ h)

theorem scalar (v : G.V) : (A.atom (A.host (v, false))).2 =
    fun x => sample (G.table v) (x ∘ A.localPort v) := by
  have h : ∃ z, A.host (z, false) = A.host (v, false) := ⟨v, rfl⟩
  unfold atom
  rw [dite_eq_left h, (Prod.mk.inj (A.host.injective h.choose_spec)).1]

end Addresses

variable (F) [Fintype F]

def length := Nat.clog 2 (Nat.card (Atom F))

def label : Atom F ↪ B (length F) :=
  Classical.choice (Function.Embedding.nonempty_of_card_le (by
    rw [Fintype.card_fin, length, Nat.card_eq_fintype_card]
    exact Nat.le_pow_clog (by decide) _))

abbrev scheme (m h u : ℕ) : Scheme F where
  m := m
  h := h
  k := 0
  e := 2
  d := 3
  ℓ := length F
  decode := Function.extend (label F) (pattern u) (fun _ => pattern u (fun _ => none, fun _ => 1))

variable {F} (A : Addresses G m)

def records (h u : ℕ) : (scheme F m h u).format.obj :=
  fun i => (A.nav i, fun _ => (label F) (A.atom i))

theorem pattern_at (i : (scheme F m h u).Vtx) :
    (scheme F m h u).pattern (records A h u) i = pattern u (A.atom i.1) :=
  (label F).injective.extend_apply (pattern u) (fun _ => pattern u (fun _ => none, fun _ => 1)) (A.atom i.1)

theorem records_reciprocal (h u : ℕ) :
    Fmt.Reciprocal (.vec h (.addr (length F))) (records A h u) := A.reciprocal

end Unification.OmegaNetworks.BatchDescent.Stack
end

/-! # Spans of the initial posting -/

noncomputable section
namespace Unification.OmegaNetworks.BatchDescent.Stack.Addresses
open Coloring Assembly Packing
open scoped Classical

variable {F : Type} [Field F] [Fintype F] {a b : Wire} {m h u : ℕ} {G : Diagram F a b}
  (A : Addresses G m)

local notation "S" => scheme F m h u
local notation "R" => records A h u

def vertex (h : ℕ) : Cell h × G.V ↪ B m × B h × B 0 where
  toFun x := (A.host (x.2, false), cellIndex h x.1, 0)
  inj' := by
    intro x y he
    obtain ⟨hv, hb, _⟩ := Prod.mk.inj he |>.imp_right Prod.mk.inj
    exact Prod.ext ((cellIndex h).injective hb) (Prod.mk.inj (A.host.injective hv)).1

def span (z : Cell h) (e : G.End) := (A.vertex h (z, G.station e), A.stub e)

theorem width_eq (p : (S).Span) : (S).width R p = width u ((A.atom p.1.1).1 p.2) := by
  rw [Scheme.width, pattern_at]; rfl

theorem width_at (z : Cell h) (e : G.End) : (S).width R (A.span z e) = u := by
  rw [width_eq]
  change width u ((A.atom (A.key e).1).1 (A.key e).2) = u
  rw [A.info]; rfl

theorem direction_at (z : Cell h) (e : G.End) : (S).direction R (A.span z e) = e.isRight := by
  rw [Scheme.direction, pattern_at]
  change (((A.atom (A.key e).1).1 (A.key e).2).map Prod.fst).getD false = _
  rw [A.info]; rfl

theorem link_at (z : Cell h) (e : G.End) :
    ((S).pattern R (A.span z e).1).peer (A.span z e).1.2.2 (A.span z e).2 = (A.linkAt e).2 := by
  rw [pattern_at]
  change ((A.atom (A.key e).1).1 (A.key e).2).bind Prod.snd = _
  rw [A.info]; rfl

theorem represent (p : (S).Span) (hp : (A.atom p.1.1).1 p.2 ≠ none) :
    ∃ z e, p = A.span z e := by
  obtain ⟨e, h⟩ := A.info_of _ _ hp
  obtain ⟨hx, hy⟩ := Prod.mk.inj h
  refine ⟨(cellIndex _).symm p.1.2.1, e, Prod.ext ?_ hy.symm⟩
  exact Prod.ext hx.symm (Prod.ext ((cellIndex _).apply_symm_apply _).symm (Fin.eq_zero _))

theorem occupied (p : (S).Span) (hp : 0 < (S).width R p) : ∃ z e, p = A.span z e := by
  refine A.represent p fun he => ?_
  simp [width_eq, he, width] at hp

/-- An internal edge has two named ends. -/
def edgeEnd (e : G.E) (b : Bool) : G.End := cond b (.inr (.inr e)) (.inl (.inr e))

theorem peer_edge (z : Cell h) (e : G.E) (t : Bool) :
    (S).peer R (A.span z (edgeEnd e t)) = some (A.span z (edgeEnd e (!t))) := by
  have hz : (G.target e, false) ∈ adjacent G (G.source e, false) :=
    Finset.mem_product.mpr ⟨target_mem G e, Finset.mem_univ _⟩
  rw [Scheme.peer, link_at]
  cases t
  · exact congrArg (fun x => some ((x, cellIndex h z, 0), A.stub (.inr (.inr e)))) (A.nav_link hz)
  · exact congrArg (fun x => some ((x, cellIndex h z, 0), A.stub (.inl (.inr e))))
      (A.nav_link (adj_symm G _ _ hz))

theorem peer_outer (z : Cell h) (i : Outer a b) :
    (S).peer R (A.span z (boundaryEnd G i)) = none := by
  rw [Scheme.peer, link_at]
  cases i <;> rfl

theorem proper : (S).Proper R := by
  intro p q hp
  have used : (A.atom p.1.1).1 p.2 ≠ none := by
    intro hh
    rw [Scheme.peer, pattern_at] at hp
    simp [pattern, hh] at hp
  obtain ⟨z, e, rfl⟩ := A.represent p used
  have internal (e : G.E) (t : Bool) (hp : (S).peer R (A.span z (edgeEnd e t)) = some q) :
      (S).peer R q = some (A.span z (edgeEnd e t)) ∧
        (S).width R (A.span z (edgeEnd e t)) = (S).width R q ∧
        (S).direction R (A.span z (edgeEnd e t)) ≠ (S).direction R q := by
    rw [peer_edge, Option.some.injEq] at hp
    subst q
    rw [peer_edge, Bool.not_not, width_at, width_at, direction_at, direction_at]
    exact ⟨rfl, rfl, by cases t <;> simp [edgeEnd]⟩
  rcases e with (i|e)|(j|e)
  · have := (A.peer_outer (u := u) z (.inl i)).symm.trans hp; cases this
  · exact internal e false hp
  · have := (A.peer_outer (u := u) z (.inr j)).symm.trans hp; cases this
  · exact internal e true hp

end Unification.OmegaNetworks.BatchDescent.Stack.Addresses
end

/-! # Local pin bijections for the initial product tables -/

noncomputable section
namespace Unification.OmegaNetworks.BatchDescent.Stack.Addresses
open Assembly Packing Coloring Transcript
open scoped Classical

variable {F : Type} [Field F] [Fintype F] {a b : Wire} {m h u n : ℕ} {G : Diagram F a b}
  (A : Addresses G m)

local notation "S" => scheme F m h u
local notation "R" => records A h u

theorem port_width (v : Cell h × G.V) (p : G.Port v.2) :
    (S).width R (A.vertex h v, A.localPort v.2 p) = u := by
  simpa only [span, Diagram.station_port, stub_port] using A.width_at (u := u) v.1 (G.portEquiv ⟨v.2, p⟩)

def carrying (v : Cell h × G.V) (p : Fin u × G.Port v.2) :
    (S).LocalPin R (A.vertex h v) := ⟨A.localPort v.2 p.2, p.1.cast (A.port_width v p.2).symm⟩

private theorem bijective (v : Cell h × G.V) : Function.Bijective (A.carrying (u := u) v) := by
  constructor
  · intro x y he
    have hi := congrArg (fun p => p.2.val) he
    have hs := congrArg Sigma.fst he
    exact Prod.ext (Fin.ext hi) ((A.localPort _).injective hs)
  · rintro ⟨s, j⟩
    obtain ⟨z, e, he⟩ := A.occupied (A.vertex h v, s) (Nat.zero_lt_of_lt j.isLt)
    obtain ⟨⟨a, i⟩, rfl⟩ := G.portEquiv.surjective e
    simp only [span, Diagram.station_port, stub_port, Prod.mk.injEq, (A.vertex h).injective.eq_iff] at he
    obtain ⟨rfl, rfl⟩ := he
    exact ⟨(j.cast (A.port_width (z, a) i), i), rfl⟩

def pins (v : Cell h × G.V) : Ports (tensor (G.table v.2) u) ≃ (S).LocalPin R (A.vertex h v) :=
  (pin (G.table v.2) u).trans (Equiv.ofBijective _ (A.bijective v))

omit [Fintype F] in
private theorem eval_pattern (p : Pattern F 3 0 2) (a : Atom F) (he : p = pattern u a)
    (k : B 0) (x : ∀ s, Fin (p.width k s) → Bool) :
    p.value k x = ∏ i : Fin u, a.2 (fun s => if h : i.val < p.width k s then x s ⟨i.val, h⟩ else false) := by
  subst p; rfl

theorem value_at (v : (S).Vtx) (x : (S).LocalPin R v → Bool) :
    (S).table R v x = ∏ i : Fin u, (A.atom v.1).2
      (fun q => if h : i.val < (S).width R (v, q) then x ⟨q, ⟨i.val, h⟩⟩ else false) :=
  eval_pattern _ _ (pattern_at A v) v.2.2 (fun q i => x ⟨q, i⟩)

theorem sample_at (v : Cell h × G.V) (x : (S).LocalPin R (A.vertex h v) → Bool) :
    (S).table R (A.vertex h v) x = sample (tensor (G.table v.2) u) (x ∘ A.pins v) := by
  rw [value_at, sample_tensor, show (A.vertex h v).1 = A.host (v.2, false) from rfl, A.scalar]
  apply Finset.prod_congr rfl
  intro i _
  apply congrArg (sample (G.table v.2))
  funext q
  have lt : i.val < (S).width R (A.vertex h v, A.localPort v.2 q) := by rw [port_width]; exact i.isLt
  simp only [Function.comp_apply, dite_eq_left lt, pins, Equiv.trans_apply, Equiv.apply_symm_apply]
  rfl

theorem vacant (v : (S).Vtx) (hv : v ∉ Set.range (A.vertex h)) (x : (S).LocalPin R v → Bool) :
    (S).table R v x = 1 := by
  have hn : ¬∃ z, A.host (z, false) = v.1 := by
    rintro ⟨z, hz⟩
    refine hv ⟨((cellIndex _).symm v.2.1, z), ?_⟩
    exact Prod.ext hz (Prod.ext ((cellIndex _).apply_symm_apply _) (Fin.eq_zero _).symm)
  rw [value_at]
  simp only [atom, dite_eq_right hn, Finset.prod_const_one]

def seating (c : Cell h × Fin u ≃ Fin n) : (S).Seating R (gathered G c) where
  vertex := A.vertex h
  pin := A.pins
  cover p := by
    obtain ⟨z, e, he⟩ := A.occupied p.1 (Nat.zero_lt_of_lt p.2.isLt)
    exact ⟨(z, G.station e), congrArg Prod.fst he.symm⟩
  sample := A.sample_at
  vacant := A.vacant

end Unification.OmegaNetworks.BatchDescent.Stack.Addresses
end

/-! # A posting with one span for each original stack -/

noncomputable section
namespace Unification.OmegaNetworks.BatchDescent.Stack.Addresses
open Assembly Coloring Packing
open scoped Classical

variable {F : Type} [Field F] [Fintype F] {x y : Wire} {m h u n : ℕ} {G : Diagram F x y}
  (A : Addresses G m) (c : Cell h × Fin u ≃ Fin n)

local notation "S" => scheme F m h u
local notation "R" => records A h u

private def copyPort (t : Cell h × Fin u) (p : Σ v, G.Port v) : Σ j, (gathered G c).Port j :=
  ⟨(t.1, p.1), (pin (G.table p.1) u).symm (t.2, p.2)⟩

private theorem read (t : Cell h × Fin u) (p : G.End) (q : (gathered G c).End)
    (hp : (gathered G c).portEquiv.symm q = copyPort c t (G.portEquiv.symm p)) :
    ((A.seating c).ends q).1 = A.span t.1 p ∧ ((A.seating c).ends q).2.val = t.2.val := by
  obtain ⟨⟨v, i⟩, rfl⟩ := G.portEquiv.surjective p
  rw [Equiv.symm_apply_apply] at hp
  rw [← (gathered G c).portEquiv.apply_symm_apply q, hp, copyPort, (A.seating c).ends_at]
  have eq : (A.seating c).pin (t.1, v) ((pin (G.table v) u).symm (t.2, i)) =
      A.carrying (t.1, v) (t.2, i) :=
    congrArg (A.carrying (t.1, v)) ((pin (G.table v) u).apply_symm_apply (t.2, i))
  rw [eq]
  simp only [span, stub_port, Diagram.station_port]
  exact ⟨rfl, rfl⟩

theorem read_edge (t : Cell h × Fin u) (e : G.E) (s : Bool) :
    let q := (A.seating c).ends (edgeEnd (t, e) s)
    q.1 = A.span t.1 (edgeEnd e s) ∧ q.2.val = t.2.val := by
  apply A.read c
  cases s <;> rfl

theorem read_input (i : slots (copies x n)) :
    let r := Diagonal.port x n i
    let t := c.symm r.1
    let q := (A.seating c).ends (.inl (.inl i))
    q.1 = A.span t.1 (.inl (.inl r.2)) ∧ q.2.val = t.2.val :=
  A.read c _ _ _ rfl

theorem read_output (i : slots (copies y n)) :
    let r := Diagonal.port y n i
    let t := c.symm r.1
    let q := (A.seating c).ends (.inr (.inl i))
    q.1 = A.span t.1 (.inr (.inl r.2)) ∧ q.2.val = t.2.val :=
  A.read c _ _ _ rfl

def presentation : (S).Presentation R (gathered G c) where
  toSeating := A.seating c
  proper := A.proper
  internal e := by
    obtain ⟨t, e⟩ := e
    have a := A.read_edge c t e false
    have b := A.read_edge c t e true
    change (S).Joins R ((A.seating c).ends (edgeEnd (t, e) false)) ((A.seating c).ends (edgeEnd (t, e) true))
    exact ⟨by rw [a.1, b.1, peer_edge]; rfl, a.2.trans b.2.symm⟩
  input i := by rw [(A.read_input c i).1]; exact A.peer_outer _ (.inl _)
  output i := by rw [(A.read_output c i).1]; exact A.peer_outer _ (.inr _)

def posting : (S).Posting R (groups G c) where
  toPresentation := A.presentation c
  host := A.host
  block := (cellIndex h).toEmbedding
  stub i t := A.stub (edgeEnd i.1 t)
  index := A.index
  vertex_eq _ := rfl
  ordered i t j := by
    have h := A.read_edge c (i.2, j) i.1 t
    cases t <;> exact h
  length i t := by
    have h := A.width_at (u := u) i.2 (edgeEnd i.1 t)
    cases t <;> exact h
  dir i t := by
    have h := A.direction_at (u := u) i.2 (edgeEnd i.1 t)
    cases t <;> exact h
  link i t := by
    have h := A.link_at (u := u) i.2 (edgeEnd i.1 t)
    cases t <;> exact h

end Unification.OmegaNetworks.BatchDescent.Stack.Addresses
end

/-! # Exterior history and initial occurrence loads -/

noncomputable section
namespace Unification.OmegaNetworks.BatchDescent.Stack
open Assembly Coloring Packing Finset
open scoped Classical

variable {F : Type} [Field F] {x y : Wire} {h u m : ℕ} {G : Diagram F x y}

theorem parked (v : G.V) (t : Bool) (z : Cell h) :
    push (start G h u).park (fun _ => 1) ((v, t), z) =
      if t then (exterior G id v : ℝ) * u else 0 := by
  rw [push, ← (bit h u x y).sum_comp, Fintype.sum_prod_type, sum_comm]
  simp_rw [Fintype.sum_prod_type, start_park]
  rw [port_load]
  change (∑ i : Outer x y, ∑ s : Cell h, ∑ _ : Fin u,
    @ite ℝ (((portEnd G i, true), s) = ((v, t), z)) (Classical.propDecidable _) 1 0) = _
  simp only [Prod.mk.injEq]
  cases t <;> simp [ite_and, push, add_mul, sum_mul, ite_mul, -sum_boole]

theorem load_initial (v : G.V) (t : Bool) (z : Cell h) (k l : ℕ) :
    ((start G h u).reserve k l).load (v, t) z =
      (if t then exterior G id v else G.arity v : ℕ) * (u : ℝ) := by
  let Q := (start G h u).reserve k l
  rw [Q.load_eq ((v, t), z)]
  simp only [show Q.past ((v, t), z) = 0 from rfl, Nat.cast_zero, mul_zero, add_zero]
  change push (locate G (ordinal h u) false) (fun i => ((gathered G (ordinal h u)).arity i : ℝ)) _ +
      1 * push (start G h u).park (fun _ => 1) ((v, t), z) = _
  rw [parked, one_mul]
  have eq (i : Cell h × G.V) : (gathered G (ordinal h u)).arity i = u * G.arity i.2 := by
    simp only [Diagram.arity, wd_copies, mul_add]
  unfold push
  simp_rw [eq]
  change (∑ i : Cell h × G.V, @ite ℝ (((i.2, false), i.1) = ((v, t), z)) (Classical.propDecidable _)
    (↑(u * G.arity i.2)) 0) + _ = _
  simp only [Fintype.sum_prod_type, Prod.mk.injEq]
  cases t <;> simp [ite_and, mul_comm]

namespace Addresses
variable [Fintype F] (A : Addresses G m)
local notation "S" => scheme F m h u
local notation "R" => records A h u

def initial (k l : ℕ) : (S).Posting R ((start G h u).reserve k l) :=
  let p := A.posting (ordinal h u)
  ⟨p.toPresentation, p.host, p.block, p.stub, p.index, p.vertex_eq, p.ordered, p.length, p.dir, p.link⟩

theorem boundary (k l : ℕ) (i : Outer x y) (z : Cell h) (t : Fin u) :
    let q := ((A.initial (h := h) (u := u) k l).toPresentation.boundary (bit h u x y ((z, t), i))).val
    q.1 = A.span z (boundaryEnd G i) ∧ q.2.val = t.val := by
  let c := ordinal h u
  cases i with
  | inl i =>
    have hx := A.read_input c ((Diagonal.port x (2 ^ h * u)).symm (c (z, t), i))
    simp only [Equiv.apply_symm_apply, Equiv.symm_apply_apply] at hx
    exact hx
  | inr i =>
    have hy := A.read_output c ((Diagonal.port y (2 ^ h * u)).symm (c (z, t), i))
    simp only [Equiv.apply_symm_apply, Equiv.symm_apply_apply] at hy
    exact hy

theorem history (ht : G.Trivalent) (k l : ℕ) (hu : 0 < u) {d e : ℕ} (hd : 3 ≤ d)
    (name : Outer x y ↪ (Fin e → Bool)) :
    ∃ a : Trail.Record (scheme F m h u) h d e,
      Trail.Tracks (A.initial (h := h) (u := u) k l).toPresentation name a := by
  let host : G.V ↪ B m := ⟨fun v => A.host (v, false), fun _ _ h => (Prod.mk.inj (A.host.injective h)).1⟩
  refine Trail.initial G ht _ host hu hd name fun i z => ?_
  refine ⟨A.span z (boundaryEnd G i), A.width_at z _, ?_, A.boundary k l i z⟩
  change A.host (G.station (boundaryEnd G i), false) = _
  rw [station_boundary]; rfl

end Addresses
end Unification.OmegaNetworks.BatchDescent.Stack
end

/-!
# Initial template with constant-length block records

The counter names a side and a multiplicity from zero to three.
Both the palette and the counter length are independent of the
stack width, the number of stations and the replication factor.
-/

noncomputable section
namespace Unification.OmegaNetworks.BatchDescent.Stack
open Assembly Coloring Packing Finset
open scoped Classical

private def counterCode : Bool × Fin 4 ≃ B 3 := Fintype.equivOfCardEq (by simp)

variable (F : Type) [Field F] [Fintype F]

abbrev template (m h u : ℕ) : Template F where
  scheme := scheme F m h u
  count := 3
  load i := (counterCode.symm i).2.val * (u : ℝ)
  park i := if (counterCode.symm i).1 then (counterCode.symm i).2.val * (u : ℝ) else 0
  past _ := 0
  order := Equiv.refl _
  full := false

theorem template_width (m h u : ℕ) :
    (template F m h u).format.width = 2 ^ m * (8 * (m + 2) + 2 + 2 ^ h * (length F + 3)) :=
  (template F m h u).width

namespace Addresses
variable {F} {a b : Wire} {h u m : ℕ} {G : Diagram F a b} (A : Addresses G m) (ht : G.Trivalent)

omit [Field F] [Fintype F] in
private theorem exterior_le (v : G.V) : exterior G id v ≤ G.arity v := by
  have := site_arity G id v
  simp only [push, id_eq, sum_ite_eq', mem_univ, ite_true] at this
  apply Nat.cast_le (α := ℝ) |>.mp
  rw [this]
  exact le_add_of_nonneg_right (Nat.cast_nonneg _)

private def meter (v : G.V × Bool) : B 3 :=
  counterCode (v.2, ⟨if v.2 then exterior G id v.1 else G.arity v.1, by
    have := ht v.1
    have := exterior_le v.1
    split_ifs <;> omega⟩)

private def header (h : ℕ) (v : G.V × Bool) : (Bool × Bool) × ((B 3 → Bool × Bool) × (B h → B 3)) :=
  ((true, v.2), A.mask (A.host v), fun _ => meter ht v)

private def idle (h : ℕ) : (Bool × Bool) × ((B 3 → Bool × Bool) × (B h → B 3)) :=
  ((false, false), fun _ => (false, false), fun _ => 0)

def snapshot (h u : ℕ) : (template F m h u).format.obj :=
  (records A h u, Function.extend A.host (A.header ht h)
    (fun _ => idle h))

private theorem header_at (v : G.V × Bool) :
    (A.snapshot ht h u).2 (A.host v) = A.header ht h v :=
  A.host.injective.extend_apply (A.header ht h) (fun _ => idle h) v

/-- The same initial metadata works with any history budget. -/
def encodes (h u k l : ℕ) :
    (template F m h u).Encodes (A.snapshot ht h u) ((start G h u).reserve k l) where
  post := A.initial k l
  block _ := rfl
  live i := by
    change ((A.snapshot ht h u).2 i).1.1 = true ↔ i ∈ Set.range A.host
    by_cases hi : i ∈ Set.range A.host
    · obtain ⟨v, rfl⟩ := hi
      rw [header_at]
      exact iff_of_true rfl ⟨v, rfl⟩
    · have he : ((A.snapshot ht h u).2 i).1.1 = false := by
        exact congrArg (fun x => x.1.1) (Function.extend_apply' (A.header ht h) (fun _ => idle h) i hi)
      simp [he, hi]
  frozen v := by
    change G.V × Bool at v
    change ((A.snapshot ht h u).2 (A.host v)).1.2 = true ↔ v.2 = true
    rw [header_at]; rfl
  closed := A.closed
  reciprocal := records_reciprocal A h u
  edge v z := by
    change G.V × Bool at v z
    change _ ↔ ∃ j, A.nav (A.host v) j = A.host z ∧ (((A.snapshot ht h u).2 (A.host v)).2.1 j).1 = true
    rw [header_at]
    exact A.mask_eq v z
  core v z := by
    change G.V × Bool at v z
    change _ ↔ ∃ j, A.nav (A.host v) j = A.host z ∧ (((A.snapshot ht h u).2 (A.host v)).2.1 j).2 = true
    rw [header_at]
    exact A.mask_eq v z
  load v i := by
    change G.V × Bool at v
    change (template F m h u).load (((A.snapshot ht h u).2 (A.host v)).2.2 _) = _
    rw [header_at]
    obtain ⟨v, b⟩ := v
    rw [load_initial]
    simp only [template, header, meter, Equiv.symm_apply_apply]
  park v i := by
    change G.V × Bool at v
    change (template F m h u).park (((A.snapshot ht h u).2 (A.host v)).2.2 _) =
      push (start G h u).park (fun _ => 1) (v, i)
    rw [header_at]
    obtain ⟨v, b⟩ := v
    rw [parked]
    cases b <;> simp [template, header, meter]
  past _ _ := rfl

end Addresses
end Unification.OmegaNetworks.BatchDescent.Stack
end

/-!
# Initial data for the descent

Each nonempty active position carries at least one whole stack.
This pays for its constant-length label. A sweep extracts the
coefficients of isolated scalar stations before the first phase.
-/

noncomputable section
namespace Unification.OmegaNetworks.BatchDescent.Stack
open Assembly Coloring Packing Finset
open scoped Classical

variable {F : Type} [Field F] {x y : Wire} (S : Setup F x y)

private theorem incidence (v : S.G.V) (t : Bool) (b : Cell S.h) :
    S.first.tetherLoad ((v, t), b) + degree S.first.pair ((v, t), b) * S.U =
      (if t then 0 else S.G.arity v) * S.U := by
  have he := load_initial (G := S.G) (u := S.U) v t b S.cap S.discount
  change (S.first.tetherLoad ((v, t), b) : ℝ) + degree S.first.pair ((v, t), b) * (S.U : ℝ) +
    1 * push (start S.G S.h S.U).park (fun _ => 1) ((v, t), b) +
      S.first.rate * (0 : ℕ) = _ at he
  rw [parked] at he
  apply Nat.cast_injective (R := ℝ)
  push_cast
  cases t <;> simp at he ⊢ <;> linarith

private theorem first_tracks : S.first.Tracks S.first 1 := by
  have he (v : S.first.V) : (S.first.reach S.first v).card ≤ 1 := by
    refine (card_le_card (t := {v}) ?_).trans_eq (card_singleton v)
    intro i hi
    obtain ⟨_, h, h'⟩ := (HostNet.mem_reach _ _).mp hi
    exact mem_singleton.mpr (h'.symm.trans h)
  exact ⟨he, by simpa using he⟩

variable [Fintype F] (w M : ℕ)

abbrev initialTemplate := template F (max w (Nat.clog 2 (2 * M))) S.h S.U

def initialBudget (S : Setup F x y) (M : ℕ) : Budget :=
  ⟨6 * (S.U / S.z), length F + 1, 1, 3 * (M : ℝ) * S.count, 0⟩

local notation "T" => initialTemplate S w M

private theorem first_ready (ht : S.G.Trivalent) (hn : Nonempty S.G.V)
    (hM : Fintype.card S.G.V ≤ M) (hu : 0 < S.U) (hz : S.z ∣ S.U) (hd : 3 ≤ S.d) :
    ∃ d : Snapshot.Data S T S.U, d.G.diagram.eval = power S.G.eval S.count ∧
      Ready 8 (initialBudget S M) d.sweep := by
  let m := max w (Nat.clog 2 (2 * M))
  have hm : 2 * Fintype.card S.G.V ≤ 2 ^ m :=
    (Nat.mul_le_mul_left _ hM).trans ((Nat.le_pow_clog (by decide : 1 < 2) _).trans
      (Nat.pow_le_pow_right (by decide) (le_max_right _ _)))
  obtain ⟨a⟩ := addresses S.G m ht hm
  obtain ⟨trail, htrail⟩ := a.history (h := S.h) ht S.cap S.discount hu hd S.name
  let d : Snapshot.Data S T S.U :=
    ⟨S.first, a.snapshot ht S.h S.U, trail, a.encodes ht S.h S.U S.cap S.discount,
      htrail, HostNet.Preserves.refl _⟩
  have empty : (start S.G S.h S.U).mass = 0 := by
    change ∑ _ : (start S.G S.h S.U).V × Cell S.h, (0 : ℕ) = 0
    simp
  refine ⟨d, start_exact _, ⟨⟨(hn.some, false)⟩, d.sweep_neutral, ?_, ?_, first_tracks S, ?_, ?_⟩⟩
  · apply (d.sweep_tagged _).mpr
    rintro ⟨v, t⟩ b hab
    have hl : S.z ≤ S.first.tetherLoad ((v, t), b) + degree S.first.pair ((v, t), b) * S.U := by
      change 0 < S.first.tetherLoad ((v, t), b) + degree S.first.pair ((v, t), b) * S.U at hab
      rw [incidence] at hab ⊢
      exact (Nat.le_of_dvd hu hz).trans (Nat.le_mul_of_pos_left S.U (Nat.pos_of_mul_pos_right hab))
    apply Nat.mul_le_mul
    · exact (History.Dense.used_le.mpr (Fin.isLt _)).trans (Nat.le_succ _)
    · exact hl.trans (by change _ ≤ 0 + S.first.tetherLoad _ + degree S.first.pair _ * S.U; omega)
  · have hb : S.first.Bounded 8 8 (3 * (S.U : ℝ)) :=
      (bounded S.G (ordinal S.h S.U) ht).start_budget _ empty S.cap S.discount
    have hb' : 8 ≤ degreeBound S (T).sweep 8 :=
      (Nat.le_add_right _ _).trans (Nat.le_add_right _ _)
    refine ⟨hb.1, fun v => (hb.2.1 v).trans hb', ?_⟩
    intro v i
    refine (hb.2.2 v i).trans ?_
    change 3 * (S.U : ℝ) ≤ (6 * (S.U / S.z) : ℕ) * (S.z : ℝ)
    rw [← Nat.cast_mul, mul_assoc, Nat.div_mul_cancel hz, Nat.cast_mul]
    norm_num
    linarith [Nat.cast_nonneg (α := ℝ) S.U]
  · have hh := S.G.cost_trivalent ht
    rw [S.G.cost_eq] at hh
    have hE : Fintype.card S.G.E ≤ 3 * M := by omega
    change ((start S.G S.h S.U).X : ℝ) ≤ 3 * (M : ℝ) * S.count
    rw [start_width, Nat.cast_mul, mul_comm]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hE) (by positivity)
  · change ((start S.G S.h S.U).mass : ℝ) ≤ 0
    rw [empty, Nat.cast_zero]

theorem begin_frame (ht : S.G.Trivalent) (hn : Nonempty S.G.V)
    (hM : Fintype.card S.G.V ≤ M) (hu : 0 < S.U) (hz : S.z ∣ S.U) (hd : 3 ≤ S.d) :
    ∃ (X : Assembly.Snapshot.{1} F S.input S.output) (i : X.state) (v : X.port.obj),
      X.port.width = (S.format T).width ∧ X.eval i = power S.G.eval S.count ∧
      (∀ a b, X.encode i a b = v) ∧
      Transforms F (3 + 2 * length F) {Snapshot.sweepTable T} X
        (frame S (T).sweep S.U 8 (initialBudget S M)) (Snapshot.sweepCost S T) := by
  obtain ⟨d, he, h⟩ := first_ready S w M ht hn hM hu hz hd
  let P := fun q : Snapshot.Data S T S.U => Ready 8 (initialBudget S M) q.sweep
  refine ⟨Snapshot.restrict P, ⟨d, h⟩, d.code, rfl, he, fun _ _ => rfl, ?_⟩
  exact Snapshot.sweep (fun _ h => h) (by omega)
    (show 2 * length F ≤ 3 + 2 * length F by omega) (Set.mem_singleton _)

end Unification.OmegaNetworks.BatchDescent.Stack
end

section
/-! # Cost and control limits for the initial frame -/

namespace Unification.OmegaNetworks.BatchDescent.Stack
open Assembly Coloring

variable {F : Type} [Field F] [Fintype F] {x y : Wire}

omit [Field F] [Fintype F] in
private theorem sweep_cost (S : Setup F x y) (T : Template F) (hc : 1 ≤ T.count) :
    Snapshot.sweepCost S T + (S.format T).width ≤ 6 * (S.format T).width := by
  have he : (S.format T).width = T.scheme.format.width +
      (Format.vec T.scheme.m T.header).width + (Trail.format T.scheme S.h S.d S.e).width := by
    rw [Format.width_pair, Format.width_pair]
  have hw : 2 ^ T.scheme.m * 2 ^ T.scheme.h ≤ (S.format T).width := by
    rw [Format.width_pair, Template.width]
    apply le_trans _ (Nat.le_add_right _ _)
    apply Nat.mul_le_mul_left
    exact (Nat.le_mul_of_pos_right _ (by omega)).trans (Nat.le_add_left _ _)
  have hu : updateCost T.scheme.m T.scheme.d T.scheme.h (.addr T.scheme.ℓ) (.addr T.scheme.ℓ) ≤
      4 * T.scheme.format.width + 2 ^ T.scheme.m * 2 ^ T.scheme.h := by
    rw [updateCost, Fmt.width_rows, Format.width_addr]
    ring_nf
    omega
  unfold Snapshot.sweepCost
  omega

theorem start_bound {S : Setup F x y} {w M A L : ℕ} (hL : 8 ≤ L) (ha : L ≤ A) (hw : 1 ≤ w)
    (hm : max w (Nat.clog 2 (2 * M)) ≤ 3 * w) (he : S.e ≤ 3 * w)
    (hd : S.d ≤ L) (hh : S.h ≤ A) (ht : length F ≤ A) :
    let T := initialTemplate S w M
    Snapshot.sweepCost S T + (S.format T).width ≤
      600 * A ^ 3 * 2 ^ (T.scheme.m + S.h) + 600 * L * 2 ^ T.scheme.m * w := by
  let T := initialTemplate S w M
  have hv := Regroup.format_bound (T := T) (by omega : 2 ≤ L) ha hw rfl hm he hL hd hh ht
    (show 4 ≤ A by omega) (show 3 ≤ A by omega)
  calc
    _ ≤ 6 * (S.format T).width := sweep_cost S T (show 1 ≤ 3 by decide)
    _ ≤ 6 * (100 * A ^ 3 * 2 ^ (T.scheme.m + S.h) + 100 * L * 2 ^ T.scheme.m * w) := Nat.mul_le_mul_left 6 hv
    _ = _ := by ring

theorem first_inside (S : Setup F x y) (L : Limits) (M d : ℕ) (H : Enough S L) (hd : 3 ≤ d)
    (hp : L.start = initialBudget S M) (hm : L.m = max L.w (Nat.clog 2 (2 * M)))
    (hz : S.z ∣ S.U) (hlen : length F + 1 ≤ L.A) :
    Inside S L (initialTemplate S L.w M).sweep (initialBudget S M) S.U d 0 := by
  have hA : 4 ≤ L.A := by
    have := H.basic
    have := Nat.two_pow_pos L.r
    have := Nat.two_pow_pos S.discount
    omega
  have hw := Nat.pow_le_pow_right (by omega : 0 < L.A) H.positive
  have ha : L.A ≤ L.A ^ L.K := by simpa using hw
  have hc : L.A ≤ L.code := calc
    _ ≤ 3 * L.A ^ L.K := by omega
    _ ≤ L.extra := by
      simpa only [pow_one, Limits.extra] using
        Nat.pow_le_pow_right (by omega : 0 < 3 * L.A ^ L.K) H.positive
    _ ≤ L.code := Nat.le_mul_of_pos_left _ (by omega)
  refine ⟨?_, le_max_left _ _, ?_, hd, rfl, rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · change S.h + 0 * L.r = S.h
    omega
  · rw [hm, zero_mul, add_zero]
  · exact hA.trans ha
  · exact le_trans (by decide : 3 ≤ 4) (hA.trans ha)
  · exact (Nat.le_succ _).trans (hlen.trans hc)
  · simp [hp]
  · change S.U ≤ 6 * (S.U / S.z) * S.z
    rw [mul_assoc, Nat.div_mul_cancel hz]
    omega
  · simp [hp]
  · exact Nat.zero_lt_one
  · simp [hp]
  · exact mul_nonneg (by positivity) (by positivity)
  · exact le_rfl
  · simp [hp]

end Unification.OmegaNetworks.BatchDescent.Stack
end

section
/-!
# Size allowance for a replicated transfer

After J halvings the internal budget contributes at the reduced rate.
Exterior bits are still charged once per copy.
-/

namespace Unification.OmegaNetworks.BatchDescent
open Filter

def allowance (C h J k M E : ℕ) : ℕ :=
  (C + 1) * (2 ^ (h - J) * k * M + 2 ^ h * k * E)

theorem allowance_value (C h J k M E : ℕ) (hj : J ≤ h) :
    (allowance C h J k M E : ℝ) =
      (C + 1) * (2 ^ h * k : ℕ) * ((1 / 2 : ℝ) ^ J * M + E) := by
  unfold allowance
  push_cast
  rw [pow_sub₀ (2 : ℝ) (by norm_num) hj, one_div, inv_pow]
  ring

theorem allowance_small (C : ℕ) :
    ∀ᶠ w : ℕ in atTop, ∀ h J k M E : ℕ, J ≤ h → E ≤ M →
      (M : ℝ) ≤ (2 ^ w : ℕ) ^ (21 / 20 : ℝ) → ((2 ^ h * k : ℕ) : ℝ) ≤ (2 ^ w : ℕ) ^ (1 / 20 : ℝ) →
      10 ^ 38 * allowance C h J k M E ≤ 2 ^ (5 * w / 4) := by
  have ht := (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 10)).comp
    (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 2))
  filter_upwards [eventually_ge_atTop 20, ht.eventually_ge_atTop (10 ^ 38 * (C + 1) * 2)]
    with w hw hc h J k M E hj hE hM hk
  let N := (2 : ℝ) ^ w
  have hp : 0 < N := pow_pos (by norm_num) _
  change 10 ^ 38 * ((C : ℝ) + 1) * 2 ≤ N ^ (1 / 10 : ℝ) at hc
  simp only [Nat.cast_pow, Nat.cast_ofNat] at hM hk
  have hs : (1 / 2 : ℝ) ^ J * M + E ≤ 2 * M := by
    have he : (E : ℝ) ≤ M := Nat.cast_le.mpr hE
    have hu : (1 / 2 : ℝ) ^ J ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    linarith [mul_le_mul_of_nonneg_right hu (Nat.cast_nonneg (α := ℝ) M)]
  have hf : (w : ℝ) * (6 / 5 : ℝ) ≤ (5 * w / 4 : ℕ) := by
    have he : 6 * w ≤ 5 * (5 * w / 4) := by omega
    have hr : 6 * (w : ℝ) ≤ 5 * (5 * w / 4 : ℕ) := by exact_mod_cast he
    linarith
  have hb : (10 : ℝ) ^ 38 * allowance C h J k M E ≤ (2 : ℝ) ^ (5 * w / 4) := calc
    _ ≤ 10 ^ 38 * (((C : ℝ) + 1) * (2 ^ h * k : ℕ) * (2 * M)) := by rw [allowance_value _ _ _ _ _ _ hj]; gcongr
    _ = (10 ^ 38 * ((C : ℝ) + 1) * 2) * (2 ^ h * k : ℕ) * M := by ring
    _ ≤ N ^ (1 / 10 : ℝ) * N ^ (1 / 20 : ℝ) * N ^ (21 / 20 : ℝ) := by gcongr
    _ = N ^ (6 / 5 : ℝ) := by rw [← Real.rpow_add hp, ← Real.rpow_add hp]; norm_num
    _ = (2 : ℝ) ^ ((w : ℝ) * (6 / 5 : ℝ)) := (Real.rpow_natCast_mul (by norm_num) _ _).symm
    _ ≤ _ := by rw [← Real.rpow_natCast]; exact Real.rpow_le_rpow_of_exponent_le (by norm_num) hf
  exact_mod_cast hb

end Unification.OmegaNetworks.BatchDescent
end

section
/-! # A polynomial bound for the short control fields -/

namespace Unification.OmegaNetworks.BatchDescent

theorem Limits.polynomial (L : Limits) (ha : 100 ≤ L.A) (hk : 1 ≤ L.K)
    (hs : L.steps ≤ L.A) (ht : L.start.tag ≤ L.A) :
    1 + L.code + (1 + L.steps) * L.small ^ L.K ≤ L.A ^ ((L.K + 3) ^ 5) := by
  let X := L.A ^ ((L.K + 3) ^ 2)
  have ha' : 0 < L.A := by omega
  have hAX : L.A ≤ X := by
    simpa using Nat.pow_le_pow_right ha' (show 1 ≤ (L.K + 3) ^ 2 by nlinarith)
  have hx : 100 ≤ X := ha.trans hAX
  have mono {i j : ℕ} (he : i ≤ j) : X ^ i ≤ X ^ j := Nat.pow_le_pow_right (by omega) he
  have hpow : L.A ^ L.K ≤ X := Nat.pow_le_pow_right ha' (by nlinarith)
  have he : L.extra ≤ X := calc
    _ ≤ (L.A ^ (L.K + 1)) ^ L.K := Nat.pow_le_pow_left
      (by rw [pow_succ']; exact Nat.mul_le_mul_right _ (by omega)) _
    _ ≤ X := by rw [← pow_mul]; exact Nat.pow_le_pow_right ha' (by nlinarith)
  have htag : L.maxTag ≤ X ^ 3 := calc
    _ ≤ X + X * X := Nat.add_le_add (ht.trans hAX) (Nat.mul_le_mul (hs.trans hAX) he)
    _ ≤ X ^ 3 := by nlinarith [Nat.mul_le_mul_right (X ^ 2) hx]
  have hcode : L.code ≤ X ^ 5 := calc
    _ ≤ (1 + X ^ 3) * X := Nat.mul_le_mul (Nat.add_le_add_left htag 1) he
    _ ≤ (X ^ 3 + X ^ 3) * X := by gcongr; exact Nat.one_le_pow _ _ (by omega)
    _ = 2 * X ^ 4 := by ring
    _ ≤ X ^ 5 := by rw [show X ^ 5 = X * X ^ 4 by ring]; gcongr; omega
  have hsmall : L.small ≤ X ^ 6 := calc
    _ ≤ 4 * X + X ^ 5 + X ^ 3 := by unfold Limits.small; gcongr
    _ ≤ 6 * X ^ 5 := by
      have := mono (show 3 ≤ 5 by decide)
      have := mono (show 1 ≤ 5 by decide)
      simp only [pow_one] at this
      omega
    _ ≤ X ^ 6 := by rw [show X ^ 6 = X * X ^ 5 by ring]; gcongr; omega
  have hbig : L.small ^ L.K ≤ X ^ (6 * L.K) := by rw [pow_mul]; gcongr
  have hbig' : L.code ≤ X ^ (6 * L.K) := hcode.trans (mono (by omega))
  have hone := Nat.one_le_pow (6 * L.K) X (by omega)
  calc
    _ ≤ X ^ (6 * L.K) + X ^ (6 * L.K) + (1 + X) * X ^ (6 * L.K) := by
      have := hs.trans hAX
      gcongr
    _ = (3 + X) * X ^ (6 * L.K) := by ring
    _ ≤ X ^ 2 * X ^ (6 * L.K) := Nat.mul_le_mul_right _ (by nlinarith)
    _ = L.A ^ ((L.K + 3) ^ 2 * (2 + 6 * L.K)) := by unfold X; rw [← pow_add, ← pow_mul]
    _ ≤ _ := Nat.pow_le_pow_right ha' (by ring_nf; omega)

end Unification.OmegaNetworks.BatchDescent
end

section
/-! # Padding the initial set of hosts to a power of two -/

namespace Unification.OmegaNetworks.BatchDescent.Stack

theorem hostCount {w M : ℕ} (hw : 100 ≤ w)
    (hl : 2 ^ w ≤ M) (hu : (M : ℝ) ≤ (2 ^ w : ℕ) ^ (21 / 20 : ℝ)) :
    let m := max w (Nat.clog 2 (2 * M))
    m ≤ 3 * w / 2 ∧ 2 ^ m ≤ 4 * M := by
  have hw' : (w : ℝ) * (21 / 20 : ℝ) + 1 ≤ (3 * w / 2 : ℕ) := by
    have hb : 21 * w + 20 ≤ 20 * (3 * w / 2) := by omega
    have : 21 * (w : ℝ) + 20 ≤ 20 * (3 * w / 2 : ℕ) := by exact_mod_cast hb
    linarith
  have hb : 2 * M ≤ 2 ^ (3 * w / 2) := by
    have hb' : (2 : ℝ) * M ≤ (2 : ℝ) ^ (3 * w / 2) := calc
      _ ≤ 2 * ((2 : ℝ) ^ w) ^ (21 / 20 : ℝ) := by
        simpa only [Nat.cast_pow, Nat.cast_ofNat] using (mul_le_mul_of_nonneg_left hu (by norm_num : (0 : ℝ) ≤ 2))
      _ = (2 : ℝ) ^ ((w : ℝ) * (21 / 20 : ℝ) + 1) := by
        rw [Real.rpow_add (by norm_num), Real.rpow_one, Real.rpow_natCast_mul (by norm_num), mul_comm]
      _ ≤ _ := by
        rw [← Real.rpow_natCast]
        exact Real.rpow_le_rpow_of_exponent_le (by norm_num) hw'
    exact_mod_cast hb'
  let m := Nat.clog 2 (2 * M)
  have hlo : w < m := (Nat.lt_clog_iff_pow_lt (by decide)).mpr (by have := Nat.two_pow_pos w; omega)
  have hhi : m ≤ 3 * w / 2 := (Nat.clog_le_iff_le_pow (by decide)).mpr hb
  change max w m ≤ _ ∧ 2 ^ (max w m) ≤ _
  rw [max_eq_right hlo.le]
  refine ⟨hhi, ?_⟩
  have hh : 2 ^ (m - 1) < 2 * M := (Nat.lt_clog_iff_pow_lt (by decide)).mp (by omega : m - 1 < m)
  rw [show m = (m - 1) + 1 by omega, pow_succ]
  omega

theorem name_exists {x y : Wire} {M w : ℕ}
    (size : wd x + wd y ≤ M) (bound : Nat.clog 2 (2 * M) ≤ 3 * w / 2) :
    Nonempty (Outer x y ↪ (Fin (2 * w) → Bool)) := by
  classical
  apply Function.Embedding.nonempty_of_card_le
  simp only [Outer, Fintype.card_sum, card_slots, Fintype.card_fun, Fintype.card_fin, Fintype.card_bool]
  exact size.trans ((by omega : M ≤ 2 * M).trans
    ((Nat.le_pow_clog (by decide : 1 < 2) (2 * M)).trans
      (Nat.pow_le_pow_right (by decide) (by omega))))

end Unification.OmegaNetworks.BatchDescent.Stack
end

section
/-!
# Paying for the last transfer of control records

The cost per host of long addresses must have an exponent independent
of the reserve. This calculation keeps it separate from the short
record cost per occurrence until after regrouping.
-/

namespace Unification.OmegaNetworks.BatchDescent.Regroup

theorem raised {a b J n : ℕ} (hn : n * a ≤ b) : (2 ^ (a * J) : ℕ) ^ n ≤ 2 ^ (b * J) := by
  rw [← pow_mul, show a * J * n = (n * a) * J by ring]
  exact Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_right _ hn)

theorem capacities {M h m t R J k L : ℕ} (ht : t = k + R * J) (hh : t ≤ h)
    (hs : 2 ^ m ≤ M * 2 ^ (h - t) * L) :
    2 ^ (m + t) ≤ M * 2 ^ h * L ∧ 2 ^ (m + k) ≤ M * 2 ^ (h - R * J) * L := by
  have step (i : ℕ) : 2 ^ (m + i) ≤ M * 2 ^ (h - t + i) * L := by
    rw [pow_add, pow_add]
    calc
      _ ≤ (M * 2 ^ (h - t) * L) * 2 ^ i := Nat.mul_le_mul_right _ hs
      _ = _ := by ring
  constructor
  · simpa only [Nat.sub_add_cancel hh] using step t
  · simpa only [show h - t + k = h - R * J by omega] using step k

theorem expenses {M h m t R J k A L w n i f : ℕ}
    (hl : 1000000 ≤ L) (ha : L ≤ A) (ht : t = k + R * J) (hh : t ≤ h)
    (hs : 2 ^ m ≤ M * 2 ^ (h - t) * L)
    (hn : n ≤ M * 2 ^ h * A)
    (hi : i ≤ 100 * A ^ 3 * 2 ^ (m + t) + 100 * L * 2 ^ m * w)
    (hf : f ≤ 100 * A ^ 3 * 2 ^ (m + k + (t - k)) + 100 * L * 2 ^ (m + k) * w) :
    n + 1000 * (i + f) + f ≤ M * 2 ^ h * A ^ 5 + M * 2 ^ (h - R * J) * L ^ 3 * w := by
  obtain ⟨hb, hp⟩ := capacities ht hh hs
  have hp' := (Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.le_add_right m k)).trans hp
  rw [show m + k + (t - k) = m + t by omega] at hf
  let X := M * 2 ^ h
  let Y := M * 2 ^ (h - R * J)
  let B := 100 * A ^ 3 * (X * A) + 100 * L * (Y * L) * w
  have hb' : 2 ^ (m + t) ≤ X * A := hb.trans (Nat.mul_le_mul_left _ ha)
  have cost (s : ℕ) (h : s ≤ Y * L) : 100 * A ^ 3 * 2 ^ (m + t) + 100 * L * s * w ≤ B := by
    exact Nat.add_le_add (Nat.mul_le_mul_left _ hb')
      (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ h))
  have hi' := hi.trans (cost _ hp')
  have hf' := hf.trans (cost _ hp)
  have hA : A ≤ A ^ 4 := by
    simpa only [pow_one] using Nat.pow_le_pow_right (show 0 < A by omega) (by decide : 1 ≤ 4)
  calc
    _ ≤ X * A ^ 4 + 2001 * B := by
      have hn' : n ≤ X * A ^ 4 := hn.trans (Nat.mul_le_mul_left _ hA)
      omega
    _ = X * A ^ 4 * 200101 + Y * L ^ 2 * 200100 * w := by unfold B; ring
    _ ≤ X * A ^ 4 * A + Y * L ^ 2 * L * w := by gcongr <;> omega
    _ = _ := by unfold X Y; ring

end Unification.OmegaNetworks.BatchDescent.Regroup
end

/-!
# Lengths of control records throughout a sequence of beats

The loop executes a linear number of phases. Keeping an additional
quadratic number of block bits in reserve absorbs all fixed powers of
the global address width. Those extra bits are removed at the end.
-/

noncomputable section
namespace Unification.OmegaNetworks.BatchDescent.Horizon
open Filter
variable {F : Type} [Field F] (P : Recipe F) (K d : ℕ)

def lane := 20 + P.b + P.n * K + P.H + d
def label := 2 * lane P K d * (K + 3) ^ 5
def result (R : ℕ) := R + label P K d + 10 * lane P K d

theorem lane_min : 20 ≤ lane P K d := by unfold lane; omega
theorem lane_label : lane P K d ≤ label P K d := by
  unfold label
  exact (by omega : _ ≤ 2 * lane P K d).trans (Nat.le_mul_of_pos_right _ (by positivity))

theorem dyad {i j : ℕ} (h : i ≤ j) : (2 : ℕ) ^ i ≤ 2 ^ j := Nat.pow_le_pow_right (by decide) h

theorem mono (J : ℕ) {i j : ℕ} (h : i ≤ j) : (2 : ℕ) ^ (i * J) ≤ 2 ^ (j * J) :=
  dyad (Nat.mul_le_mul_right _ h)

theorem power (n k : ℕ) : k ^ n ≤ 2 ^ (k * n) := by
  rw [pow_mul]
  exact Nat.pow_le_pow_left (Nat.lt_two_pow_self (n := k)).le _

private theorem quadratic (k : ℕ) : ∀ᶠ j : ℕ in atTop, k * j ^ 2 ≤ 2 ^ j := by
  filter_upwards [replication (κ := 1) zero_lt_one k] with j h
  have hh := h (2 ^ j) le_rfl
  rw [Real.rpow_one] at hh
  exact (pow_le_pow_iff_right₀ (by norm_num : (1 : ℝ) < 2)).mp hh

/-- The bounds that only need to hold beyond a fixed beat count. -/
structure Large [Fintype F] (R B J : ℕ) : Prop where
  beats : 20 ≤ J
  spare : (2 * B + 3) * K ≤ J
  factors : 100 + Stack.length F + K + (P.n + label P K d + 2 * B) * J +
    P.n * J * K + (K + 1) * (P.blocks (R + J) J + 1) ≤ 2 ^ J

theorem large [Fintype F] (R B : ℕ) : ∀ᶠ J : ℕ in atTop, Large P K d R B J := by
  let c := 100 + Stack.length F + K + (P.n + label P K d + 2 * B) + P.n * K +
    (K + 1) * (R + 1 + P.n * (P.H + 5) + 1)
  filter_upwards [eventually_ge_atTop 20, eventually_ge_atTop ((2 * B + 3) * K), quadratic c] with j hj hr h
  refine ⟨hj, hr, le_trans ?_ h⟩
  have hj' : j ≤ j ^ 2 := by nlinarith
  have hj'' : 1 ≤ j ^ 2 := by omega
  have hblocks : P.blocks (R + j) j + 1 ≤ (R + 1 + P.n * (P.H + 5) + 1) * j ^ 2 := by
    unfold Recipe.blocks Recipe.group
    nlinarith only [Nat.mul_le_mul_left R hj', hj'']
  unfold c
  nlinarith only [Nat.mul_le_mul_left (K + 1) hblocks,
    Nat.mul_le_mul_left (100 + Stack.length F + K) hj'',
    Nat.mul_le_mul_left (P.n + label P K d + 2 * B + P.n * K) hj']

theorem growth {J : ℕ} (hj : 1 ≤ J) :
    6 * K ^ (P.n * J) * P.b ^ J ≤ 2 ^ (lane P K d * J) ∧
    4 * 2 ^ (P.n * J * K) ≤ 2 ^ (lane P K d * J) := by
  have hm : 3 + K * (P.n * J) + P.b * J ≤ lane P K d * J := by
    unfold lane
    nlinarith only [hj, Nat.zero_le (P.H * J), Nat.zero_le (d * J)]
  constructor
  · calc
      _ ≤ 2 ^ 3 * 2 ^ (K * (P.n * J)) * 2 ^ (P.b * J) :=
        Nat.mul_le_mul (Nat.mul_le_mul (by decide) (power _ _)) (power _ _)
      _ ≤ _ := by rw [← pow_add, ← pow_add]; exact dyad hm
  · rw [show (4 : ℕ) = 2 ^ 2 by decide, ← pow_add]
    exact dyad (by nlinarith only [hm, Nat.zero_le (P.b * J)])

theorem tolerance {J : ℕ} (hj : 1 ≤ J) (hH : 4 ^ (P.n * (K + 2) + K + 2) ≤ P.H) :
    (24 * K * K ^ (P.n * J) * 2 ^ (P.n * J * K) : ℕ) ≤ (1 / 2 : ℝ) ^ J * (2 : ℝ) ^ P.group J := by
  have hp : 2 * K * K ^ (P.n * J) * 2 ^ (P.n * J * K) ≤ P.H ^ J := calc
    _ ≤ 2 ^ 1 * 2 ^ K * 2 ^ (K * (P.n * J)) * 2 ^ (P.n * J * K) :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul
        (Nat.mul_le_mul_left _ (Nat.lt_two_pow_self (n := K)).le) (power _ _))
    _ ≤ (4 ^ (P.n * (K + 2) + K + 2)) ^ J := by
      rw [← pow_add, ← pow_add, ← pow_add, show (4 : ℕ) = 2 ^ 2 by decide, ← pow_mul, ← pow_mul]
      apply dyad
      nlinarith only [hj, Nat.mul_le_mul_left K hj, Nat.zero_le (P.n * J)]
    _ ≤ _ := Nat.pow_le_pow_left hH _
  refine le_trans ?_ (P.group_room J hj)
  have ht : 24 * K * K ^ (P.n * J) * 2 ^ (P.n * J * K) ≤ 12 * P.H ^ J := by
    simpa only [← mul_assoc, show 12 * 2 = 24 from rfl] using Nat.mul_le_mul_left 12 hp
  exact_mod_cast ht

end Unification.OmegaNetworks.BatchDescent.Horizon
end

/-! # Common limits for the elementary phases -/

noncomputable section
namespace Unification.OmegaNetworks.BatchDescent.Horizon
variable {F : Type} [Field F] [Fintype F] {x y : Wire}

def cap (P : Recipe F) (K J M copies : ℕ) := 6 * K ^ (P.n * J) * M * copies

def limits (P : Recipe F) (K d J M w : ℕ) (S : Setup F x y) : Limits :=
  ⟨max w (Nat.clog 2 (2 * M)), P.n * J, w, P.group J, K, 2 ^ ((2 * lane P K d) * J),
    Stack.initialBudget S M, (1 / 2 : ℝ) ^ J * M * S.count⟩

structure Fit (P : Recipe F) (K d R B J M w : ℕ) (S : Setup F x y) : Prop where
  large : Large P K d R B J
  pos : 1 ≤ K
  room : 4 ^ (P.n * (K + 2) + K + 2) ≤ P.H
  gain : label P K d + 10 ≤ B
  height : S.h = P.blocks (R + J) J
  size : S.U = P.b ^ J * S.z
  zpos : 0 < S.z
  unit : S.U ≤ w
  degree : S.d = 2 ^ (lane P K d * J)
  names : S.e ≤ 3 * w
  capacity : S.cap = cap P K J M S.count
  discount : S.discount = P.group J
  trivalent : S.G.Trivalent
  diagram : Fintype.card S.G.V + wd x + wd y ≤ M
  hosts : max w (Nat.clog 2 (2 * M)) ≤ 3 * w / 2
  padding : 2 ^ (max w (Nat.clog 2 (2 * M))) ≤ 4 * M
  lower : 2 ^ (B * J) ≤ w
  upper : w ≤ 2 ^ (2 * B * J)

variable {P : Recipe F} {K d R B J M w : ℕ} {S : Setup F x y}
variable (h : Fit P K d R B J M w S)
local notation "Λ" => limits P K d J M w S
local notation "l" => lane P K d
local notation "g" => label P K d
include h

theorem Fit.factors : 100 + Stack.length F + K + (P.n * J + g * J + 2 * B * J) +
    P.n * J * K + (K * (S.h + 1) + (S.h + 1)) ≤ 2 ^ J := by
  simpa only [h.height, add_mul, one_mul] using h.large.factors

theorem Fit.unit_load : (Λ).start.load = 6 * P.b ^ J := by
  change 6 * (S.U / S.z) = _
  rw [h.size, Nat.mul_div_cancel _ h.zpos]

theorem Fit.lanes : 2 ^ J ≤ S.d ∧ S.d ≤ (Λ).A := by
  rw [h.degree]
  refine ⟨dyad (Nat.le_mul_of_pos_left _ (by have := lane_min P K d; omega)), ?_⟩
  exact mono _ (by omega)

theorem Fit.headroom : 4 * 2 ^ (g * J) ≤ w := calc
  _ = 2 ^ (2 + g * J) := by rw [pow_add]; rfl
  _ ≤ _ := (dyad (by
    have := Nat.mul_le_mul_right J h.gain
    rw [add_mul] at this
    have := h.large.beats
    omega)).trans h.lower

theorem Fit.poly : 1 + (Λ).code + (1 + (Λ).steps) * (Λ).small ^ K ≤ 2 ^ (g * J) := by
  have hh := h.factors
  have hb := h.lanes.1.trans h.lanes.2
  have hp := (Λ).polynomial (by omega) h.pos (by change P.n * J ≤ _; omega)
    (by change Stack.length F + 1 ≤ _; omega)
  exact hp.trans (Regroup.raised (by unfold label; exact le_of_eq (mul_comm ..)))

theorem Fit.address :
    (Λ).host + K * (S.h + 1) ≤ 2 * w ∧ K ≤ 2 ^ (Λ).r ∧ (Λ).steps * (Λ).r ≤ S.h := by
  have ht : P.n * J * P.group J ≤ S.h := by rw [h.height]; exact Nat.le_add_left ..
  have hJ : 2 ^ J ≤ 2 ^ (g * J) := dyad (Nat.le_mul_of_pos_left _
    ((lane_min P K d).trans (lane_label P K d) |>.trans' (by decide : 1 ≤ 20)))
  have hw := h.headroom
  have hh := h.factors
  have hhi := h.hosts
  have hK : 2 ^ J ≤ 2 ^ P.group J :=
    dyad (Nat.le_mul_of_pos_left _ (show 0 < P.H + 5 by omega))
  refine ⟨?_, (show K ≤ 2 ^ J by omega).trans hK, ht⟩
  change max w (Nat.clog 2 (2 * M)) + P.n * J * (P.group J + K) + K * (S.h + 1) ≤ 2 * w
  rw [mul_add]
  omega

theorem Fit.basic :
    100 + 2 ^ (Λ).r + S.h + Nat.clog 2 (1 + S.U) + 2 ^ S.discount +
      K ^ (P.n * J) * (Λ).start.load + S.d ≤ (Λ).A := by
  have hj := h.large.beats
  have hu : Nat.clog 2 (1 + S.U) ≤ 2 * B * J + 1 := by
    apply (Nat.clog_le_iff_le_pow (by decide)).mpr
    rw [pow_succ]
    have := h.unit.trans h.upper
    have := Nat.two_pow_pos (2 * B * J)
    omega
  have hr : 2 ^ P.group J ≤ S.d := by
    rw [h.degree]
    exact mono _ (by unfold lane; omega)
  have hb : K ^ (P.n * J)* (Λ).start.load ≤ S.d := by
    rw [h.unit_load, h.degree, ← mul_assoc, mul_comm _ 6]
    exact (growth P K d (by omega)).1
  have hh := h.factors
  have hd := h.lanes.1
  have hs : 5 * S.d ≤ (Λ).A := by
    change 5 * S.d ≤ 2 ^ ((2 * l) * J)
    rw [show 2 * l * J = l * J + l * J by ring, pow_add, ← h.degree]
    exact Nat.mul_le_mul_right _ (by omega)
  change 100 + 2 ^ P.group J + _ + _ + _ + _ + _ ≤ _
  rw [h.discount]
  omega

end Unification.OmegaNetworks.BatchDescent.Horizon
end

/-!
# Uniform headroom through a batch

Reserve enough space for all incidence histories. Their discounted
mass costs at most one additional copy of the prescribed width error.
-/

noncomputable section
namespace Unification.OmegaNetworks.BatchDescent.Horizon
variable {F : Type} [Field F] [Fintype F] {x y : Wire}
variable {P : Recipe F} {K d R B J M w : ℕ} {S : Setup F x y}
variable (h : Fit P K d R B J M w S)
local notation "Λ" => limits P K d J M w S
local notation "l" => lane P K d
local notation "g" => label P K d

include h

private theorem loss :
    ((24 * K * K ^ (P.n * J) * 2 ^ (P.n * J * K) * M * S.count : ℕ) : ℝ) ≤ (Λ).σ * (2 : ℝ) ^ P.group J := by
  have he := tolerance P K (J := J) (by have := h.large.beats; omega) h.room
  rw [Nat.cast_mul, Nat.cast_mul]
  calc
    _ ≤ ((1 / 2 : ℝ) ^ J * (2 : ℝ) ^ P.group J) * M * S.count := by gcongr
    _ = _ := by unfold limits; dsimp only; ring

theorem Fit.exterior :
    S.fringe.Z ≤ (S.count : ℝ) * (wd x + wd y : ℕ) + (Λ).σ := by
  have hc : S.cap ≤ 24 * K * K ^ (P.n * J) * 2 ^ (P.n * J * K) * M * S.count := by
    rw [h.capacity]
    unfold cap
    have hk := h.pos
    have hK : 6 * K ^ (P.n * J) ≤ 24 * K * K ^ (P.n * J) := Nat.mul_le_mul_right _ (by omega)
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
      (hK.trans (Nat.le_mul_of_pos_right _ (by positivity))))
  have hr : S.fringe.reserve ≤ (Λ).σ := by
    change (S.cap : ℝ) / (2 : ℝ) ^ S.discount ≤ _
    rw [h.discount, div_le_iff₀ (by positivity)]
    exact (Nat.cast_le.mpr hc).trans (loss h)
  change (∑ _ : Stack.Outer S.input S.output, (1 : ℝ)) + _ ≤ _
  refine add_le_add ?_ hr
  simp [Stack.Outer, Setup.input, Setup.output, wd_copies, mul_add]

private theorem history :
    (K ^ (P.n * J) : ℕ) * ((Λ).start.mass + (Λ).start.width + (S.fringe.Z + (Λ).σ)) ≤ S.cap := by
  have he := h.exterior
  have hs : (Λ).σ ≤ (M : ℝ) * S.count := by
    have hb : (1 / 2 : ℝ) ^ J ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_left (Nat.cast_nonneg _) hb) (by positivity)
  have hm : wd x + wd y ≤ M := by have := h.diagram; omega
  have hE : (S.count : ℝ) * (wd x + wd y : ℕ) ≤ M * S.count := by rw [mul_comm]; gcongr
  have ht : (Λ).start.mass + (Λ).start.width + (S.fringe.Z + (Λ).σ) ≤ 6 * M * S.count := by
    change 0 + 3 * (M : ℝ) * S.count + _ ≤ _
    linarith only [he, hE, hs]
  rw [h.capacity]
  calc
    _ ≤ (K ^ (P.n * J) : ℕ) * (6 * (M : ℝ) * S.count) := mul_le_mul_of_nonneg_left ht (by positivity)
    _ = _ := by unfold cap; push_cast; ring

private theorem slack :
    ((K * (K ^ (P.n * J) * (Λ).start.load * S.z) * 2 ^ ((Λ).seats S.h) : ℕ) : ℝ) ≤ (Λ).σ * (2 : ℝ) ^ P.group J := by
  refine le_trans (Nat.cast_le.mpr ?_) (loss h)
  rw [h.unit_load]
  have hm : 2 ^ ((Λ).seats S.h) ≤ (4 * M) * 2 ^ S.h * 2 ^ (P.n * J * K) := by
    unfold Limits.seats
    rw [pow_add, pow_add]
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ h.padding)
  calc
    _ ≤ K * (K ^ (P.n * J) * (6 * P.b ^ J) * S.z) * ((4 * M) * 2 ^ S.h * 2 ^ (P.n * J * K)) := Nat.mul_le_mul_left _ hm
    _ = _ := by unfold Setup.count; rw [h.size]; ring

theorem Fit.enough : Enough S Λ := by
  obtain ⟨hh, hk, ht⟩ := h.address
  have hp := h.poly
  have he := h.headroom
  have hj := h.large.beats
  have hb := h.factors
  have hu := h.lanes.1.trans h.lanes.2
  refine ⟨h.trivalent, h.zpos, h.names, h.pos, ht, hk, le_max_left .., hh, h.basic, ?_, ?_, ?_,
    history h, slack h⟩
  · have hz : Nat.clog 2 (1 + (Λ).code) ≤ g * J :=
      (Nat.clog_le_iff_le_pow (by decide)).mpr (by omega)
    have hx := Nat.pow_le_pow_right (show 0 < (Λ).A by omega) h.pos
    rw [pow_one] at hx
    exact hz.trans ((show g * J ≤ (Λ).A by omega).trans hx)
  · change (Λ).small ^ K ≤ w / 4
    have := Nat.le_mul_of_pos_left ((Λ).small ^ K) (show 0 < 1 + (Λ).steps by omega)
    omega
  · change 3 * (K ^ (P.n * J) * 1) ≤ S.d
    rw [h.degree, mul_one]
    refine le_trans ?_ (growth P K d (J := J) (by omega)).1
    have hb' := P.b_pos
    exact (Nat.mul_le_mul_right _ (by decide : 3 ≤ 6)).trans (Nat.le_mul_of_pos_right _ (by positivity))

end Unification.OmegaNetworks.BatchDescent.Horizon
end

/-! # Uniform bounds on global computations and short labels -/

noncomputable section
namespace Unification.OmegaNetworks.BatchDescent.Horizon
variable {F : Type} [Field F] [Fintype F] {x y : Wire}
variable {P : Recipe F} {K d R B J M w : ℕ} {S : Setup F x y}
variable (h : Fit P K d R B J M w S)
local notation "Λ" => limits P K d J M w S
local notation "l" => lane P K d
local notation "g" => label P K d
local notation "X" => (2 ^ (l * J) : ℕ)
local notation "Y" => (2 ^ (g * J) : ℕ)
local notation "T₀" => Stack.initialTemplate S w M
include h

theorem Fit.dominate : 10000 ≤ X ∧ 2 ^ J ≤ X ∧ X ≤ Y ∧ (Λ).A ^ K ≤ Y := by
  have hx : 2 ^ J ≤ X := h.lanes.1.trans_eq h.degree
  have hi := dyad h.large.beats
  refine ⟨(by omega), hx, mono J (lane_label P K d), ?_⟩
  apply Regroup.raised
  unfold label
  rw [mul_comm K]
  gcongr
  exact (Nat.le_add_right _ _).trans (Nat.le_self_pow (by decide) _)

theorem Fit.terminalHeight : S.h = (Λ).steps * (Λ).r + (J ^ 2 + R * J) := by
  change S.h = P.n * J * P.group J + (J ^ 2 + R * J)
  rw [h.height, Recipe.blocks]
  ring

theorem Fit.reservePower : (100 + w + (Λ).small) ^ K ≤ 2 ^ (J ^ 2) ∧ w ≤ 2 ^ S.h := by
  obtain ⟨hx, hj, hxy, _⟩ := h.dominate
  have hw := h.headroom
  have hu := h.upper
  have hk := h.pos
  have hb : (Λ).small ≤ w := by
    have hsmall : (Λ).small ^ K ≤ w / 4 := h.enough.labels
    have hh := Nat.le_self_pow (by omega : K ≠ 0) (Λ).small
    omega
  have ht : 100 + w + (Λ).small ≤ 2 ^ (2 * B * J + 3) := by rw [pow_add]; omega
  have ha : (100 + w + (Λ).small) ^ K ≤ 2 ^ (J ^ 2) := calc
    _ ≤ (2 ^ (2 * B * J + 3)) ^ K := Nat.pow_le_pow_left ht _
    _ ≤ _ := by
      rw [← pow_mul]
      apply dyad
      have hJ := h.large.beats
      have hR := Nat.mul_le_mul_right J h.large.spare
      nlinarith only [hR, Nat.mul_le_mul_left K (show 1 ≤ J by omega)]
  refine ⟨ha, le_trans ?_ (ha.trans (dyad (by have := h.terminalHeight; omega)))⟩
  exact (by omega : w ≤ 100 + w + (Λ).small).trans (Nat.le_self_pow (by omega) _)

theorem Fit.hosts_bound : 2 ^ (Λ).host ≤ M * 2 ^ ((Λ).steps * (Λ).r) * X ∧
    2 ^ ((Λ).seats S.h) ≤ M * 2 ^ S.h * X := by
  have hj := h.large.beats
  have hs : 4 * 2 ^ ((Λ).steps * (Λ).K) ≤ X := (growth P K d (by omega)).2
  have hm (t : ℕ) : 2 ^ ((Λ).m + t + (Λ).steps * (Λ).K) ≤ M * 2 ^ t * X := calc
    _ = 2 ^ (Λ).m * 2 ^ t * 2 ^ ((Λ).steps * (Λ).K) := by rw [pow_add, pow_add]
    _ ≤ (4 * M) * 2 ^ t * 2 ^ ((Λ).steps * (Λ).K) := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ h.padding)
    _ = M * 2 ^ t * (4 * 2 ^ ((Λ).steps * (Λ).K)) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ hs
  exact ⟨by rw [Limits.host, mul_add, ← add_assoc]; exact hm _, hm _⟩

private theorem phases : (Λ).steps * (Λ).cost S.h ≤ M * 2 ^ S.h * (2 * X * Y) := by
  have hp := h.poly
  have hh : (Λ).steps * (Λ).small ^ K ≤ Y :=
    (Nat.mul_le_mul_right _ (Nat.le_add_left _ 1)).trans (by omega)
  have hi : (Λ).steps ≤ Y := by
    obtain ⟨_, hx, hy, _⟩ := h.dominate
    have := h.factors
    change P.n * J ≤ Y
    omega
  have ht : (Λ).host + J ^ 2 ≤ (Λ).seats S.h := by
    have := h.terminalHeight
    unfold Limits.host Limits.seats
    rw [mul_add]
    omega
  have hw : 2 ^ (Λ).host * (100 + w + (Λ).small) ^ K ≤ 2 ^ ((Λ).seats S.h) := calc
    _ ≤ 2 ^ (Λ).host * 2 ^ (J ^ 2) := Nat.mul_le_mul_left _ h.reservePower.1
    _ ≤ _ := by rw [← pow_add]; exact dyad ht
  have hs := h.hosts_bound.2
  change (Λ).steps * (2 ^ (Λ).host * (100 + w + (Λ).small) ^ K + 2 ^ ((Λ).seats S.h) * (Λ).small ^ K) ≤ _
  calc
    _ = (Λ).steps * (2 ^ (Λ).host * (100 + w + (Λ).small) ^ K) + 2 ^ ((Λ).seats S.h) * ((Λ).steps * (Λ).small ^ K) := by ring
    _ ≤ Y * (M * 2 ^ S.h * X) + (M * 2 ^ S.h * X) * Y := Nat.add_le_add (Nat.mul_le_mul hi (hw.trans hs)) (Nat.mul_le_mul hs hh)
    _ = _ := by ring

theorem Fit.cost : Snapshot.sweepCost S T₀ + (Λ).steps * (Λ).cost S.h + (S.format T₀).width ≤
    M * 2 ^ S.h * 2 ^ (result P K d R * J) := by
  obtain ⟨hx, hx', hy, _⟩ := h.dominate
  have hF := h.factors
  have hM := h.hosts
  have hw := h.headroom
  have hpre := Stack.start_bound (S := S) (w := w) (M := M)
    (by omega : 8 ≤ X) le_rfl (by omega) (by omega) h.names h.degree.le (by omega) (by omega)
  have hinit : Snapshot.sweepCost S T₀ + (S.format T₀).width ≤ M * 2 ^ S.h * (4800 * X ^ 3) := calc
    _ ≤ _ := hpre
    _ ≤ 600 * X ^ 3 * ((4 * M) * 2 ^ S.h) + 600 * X ^ 3 * (4 * M) * 2 ^ S.h := by
      have hm : 2 ^ (T₀).scheme.m ≤ 4 * M := h.padding
      have hd := h.reservePower.2
      have he : X ≤ X ^ 3 := Nat.le_self_pow (by decide) _
      rw [pow_add]
      exact Nat.add_le_add (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hm))
        (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ he) hm) hd)
    _ = _ := by ring
  have hc : 4800 * X ^ 3 + 2 * X * Y ≤ X ^ 4 * Y := calc
    _ ≤ 4800 * X ^ 3 * Y + 2 * X ^ 3 * Y := Nat.add_le_add (Nat.le_mul_of_pos_right _ (by positivity))
      (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.le_self_pow (by decide) _)))
    _ = 4802 * (X ^ 3 * Y) := by ring
    _ ≤ X * (X ^ 3 * Y) := Nat.mul_le_mul_right _ (by omega)
    _ = _ := by ring
  have hd : X ^ 4 * Y ≤ 2 ^ (result P K d R * J) := by
    rw [← pow_mul, ← pow_add, show l * J * 4 + g * J = (4 * l + g) * J by ring]
    exact mono _ (by unfold result; omega)
  rw [add_right_comm]
  exact (Nat.add_le_add hinit (phases h)).trans (by rw [← mul_add]; exact Nat.mul_le_mul_left _ (hc.trans hd))

end Unification.OmegaNetworks.BatchDescent.Horizon
end

/-! # Finishing an iteration of framed phases -/

noncomputable section
namespace Unification.OmegaNetworks.BatchDescent.Regroup
open Assembly

variable {F : Type} [Field F] {x y : Wire}
    {D : Dimensions} {G : Diagram F x y} {name : Stack.Outer x y ↪ (Fin D.e → Bool)}
    {cap discount k Δ : ℕ} {T : Template F}
    {P : Budget} {M C c e R J w a l : ℕ}

local notation "src" => D.setup G name cap discount
local notation "dst" => target T.scheme k
local notation "A" => (2 ^ (a * J) : ℕ)
local notation "L" => (2 ^ (l * J) : ℕ)

theorem transfer (hn : Nonempty G.V) (hj : 20 ≤ J) (hl : 1 ≤ l) (ha : l ≤ a)
    (hc : 3 * l ≤ c) (he : 5 * a ≤ e) (hr : R ≤ a) (hw : 1 ≤ w)
    (ht : T.scheme.h = k + R * J) (hh : T.scheme.h ≤ D.h)
    (hk : T.scheme.k = 0) (hm : T.scheme.m + k ≤ 3 * w) (hw' : D.e ≤ 3 * w)
    (hd : T.scheme.d ≤ l * J) (hd' : D.d ≤ L) (hh' : D.h ≤ A)
    (tag : T.scheme.ℓ ≤ A) (spans : 2 ^ T.scheme.e ≤ A) (cnt : T.count ≤ A)
    (hosts : 2 ^ T.scheme.m ≤ M * 2 ^ (D.h - T.scheme.h) * L)
    (reach : P.reach * D.q ≤ 2 ^ (R * J)) (load : P.load ≤ 2 ^ (c * J) * D.b)
    (width : P.width ≤ C * (D.copies : ℝ) * ((1 / 2 : ℝ) ^ J * M + (wd x + wd y : ℕ)))
    {X : Assembly.Snapshot.{1} F (src).input (src).output}
    {u n : ℕ} (labels : Finset (Table F)) (few : labels.card ≤ 2 ^ (w / 4))
    (small : ∀ v ∈ labels, Processor.arity v ≤ w / 4)
    (f : Transforms F u (Allowed F w ∪ (labels : Set (Table F))) X (frame src T D.z Δ P) n)
    (first : X.state) (code : X.port.obj) (enc : ∀ i j, X.encode first i j = code)
    (eq : X.eval first = OmegaNetworks.power G.eval D.copies)
    (hcost : n + X.port.width ≤ M * 2 ^ D.h * A) :
    Nonempty (Transfer G D M C c e R J w) := by
  have hp {i j : ℕ} (h : i ≤ j) : (2 : ℕ) ^ (i * J) ≤ 2 ^ (j * J) :=
    Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_right _ h)
  have large : 1000000 ≤ L := calc
    _ ≤ 2 ^ 20 := by norm_num
    _ ≤ _ := Nat.pow_le_pow_right (by decide) (hj.trans (Nat.le_mul_of_pos_left _ hl))
  have ha' := hp ha
  have hf : (dst).h = R * J := by change T.scheme.h - k = _; omega
  have hs := Nat.pow_le_pow_right (by decide : 0 < 2) hd
  obtain ⟨Y, V, hy, net, ok⟩ := terminal (name := name) (k := k) hn (by omega) hh
    (Ready (S := src) Δ P) (by change P.reach * D.q ≤ 2 ^ (dst).h; rwa [hf]) (fun _ r => r.tracks) (le_max_left 3 u)
    (Allowed F w ∪ (labels : Set (Table F)))
  have f' := (f.widen (le_max_right 3 u) Set.Subset.rfl).comp net
  refine ⟨⟨X, Y, _, _, labels, few, small, f', first, code, enc, eq, ?_, dst, ?_, ?_, ?_, ?_, _, ?_, V, ?_⟩⟩
  · have hpre := format_bound (S := src) (T := T) (by omega : 2 ≤ L) ha' hw hk
      (by omega : T.scheme.m ≤ 3 * w) hw' hs hd' hh' tag spans cnt
    have hpost := tape_bound (S := src) (N := dst) (by omega : 2 ≤ L) ha' hw hk
      hm hw' hs hd' hh' tag spans
    have bound := expenses large ha' ht hh hosts hcost hpre (hy.le.trans hpost)
    have hsmall := Nat.mul_le_mul_left (M * 2 ^ D.h) (raised (J := J) he)
    have hlong := Nat.mul_le_mul_right w (Nat.mul_le_mul_left (M * 2 ^ (D.h - R * J)) (raised (J := J) hc))
    exact (by omega : _ ≤ (n + X.port.width) + 1000 * (((src).format T).width + Y.port.width) + Y.port.width).trans
      (bound.trans (Nat.add_le_add hsmall hlong))
  · change 2 ^ (T.scheme.m + k) * 2 ^ (R * J) ≤ _
    rw [← pow_add, add_assoc, ← ht]
    exact (capacities ht hh hosts).1.trans (Nat.mul_le_mul_left _ (hp (by omega)))
  · rw [hf]
    exact Nat.mul_le_mul_right _ (Nat.le_add_right _ _)
  · exact hd.trans (Nat.mul_le_mul_right J (by omega))
  · exact tag.trans (hp (by omega))
  · calc
      _ ≤ 100 * A ^ 3 * 2 ^ (dst).h := meta_bound (S := src) (N := dst) (by omega) hk
        (hd'.trans ha') hh' tag spans
      _ ≤ A * A ^ 3 * A := by rw [hf]; exact Nat.mul_le_mul (Nat.mul_le_mul_right _ (by omega)) (hp hr)
      _ = A ^ 5 := by ring
      _ ≤ _ := raised he
  · intro i p q
    obtain ⟨v, t, ready, hx, load', heval, hv⟩ := ok i p q
    refine ⟨t, ?_, ?_, heval, hv⟩
    · rw [hx]
      exact ready.width.trans width
    · apply load'
      intro v b
      refine (ready.bounded.2.2 v b).trans ?_
      exact_mod_cast Nat.mul_le_mul_right D.z load

end Unification.OmegaNetworks.BatchDescent.Regroup
end

/-! # Joining the initial sweep, the contraction sequence and the last transfer -/

noncomputable section
namespace Unification.OmegaNetworks.BatchDescent.Horizon
open Assembly
open scoped Classical

variable {F : Type} [Field F] [Fintype F] {x y : Wire}
variable {P : Recipe F} {K d R B J M w C : ℕ} {S : Setup F x y}

private theorem width (h : Fit P K d R B J M w S) (hc : P.C ≤ C) :
    let L := limits P K d J M w S
    (1 / 2 : ℝ) ^ J * L.start.width + P.C * (S.fringe.Z + L.σ) ≤
      (3 + 2 * C : ℕ) * (S.count : ℝ) * ((1 / 2 : ℝ) ^ J * M + (wd x + wd y : ℕ)) := by
  let L := limits P K d J M w S
  have hz : 0 ≤ S.fringe.Z := add_nonneg (Finset.sum_nonneg (fun i _ => S.fringe.nonneg i)) S.fringe.reserve_nonneg
  have hσ : 0 ≤ L.σ := by change 0 ≤ (1 / 2 : ℝ) ^ J * M * S.count; positivity
  have hb : P.C * (S.fringe.Z + L.σ) ≤ C * ((S.count : ℝ) * (wd x + wd y : ℕ) + 2 * L.σ) :=
    mul_le_mul hc (by linarith only [h.exterior]) (by positivity) (by positivity)
  change (1 / 2 : ℝ) ^ J * (3 * (M : ℝ) * S.count) + P.C * (S.fringe.Z + L.σ) ≤ _
  refine (add_le_add_right hb _).trans ?_
  change _ + C * ((S.count : ℝ) * (wd x + wd y : ℕ) + 2 * ((1 / 2 : ℝ) ^ J * M * S.count)) ≤ _
  rw [show ((3 + 2 * C : ℕ) : ℝ) = 3 + 2 * C by norm_cast]
  nlinarith only [show 0 ≤ (3 + (C : ℝ)) * (S.count : ℝ) * (wd x + wd y : ℕ) by positivity]

variable {D : Dimensions} {G : Diagram F x y}
    {name : Stack.Outer x y ↪ (Fin D.e → Bool)} {budget discount : ℕ}

local notation "src" => D.setup G name budget discount
local notation "Λ" => limits P K d J M w src
local notation "T₀" => Stack.initialTemplate src w M
local notation "lanes" => lane P K d
local notation "g" => label P K d
local notation "gains" => result P K d R

theorem collected (h : Fit P K d R B J M w src) (hc : P.C ≤ C)
    (hn : Nonempty G.V) (hq : 2 ^ (lanes * J) * D.q ≤ 2 ^ (R * J))
    (z : Completion src Λ (T₀).sweep (Stack.initialBudget src M)
      (src).U D.z 8 8 d 0 (P.n * J) ((1 / 2) ^ J) P.C) :
    Nonempty (Transfer G D M (3 + 2 * C) (3 * lanes) (5 * gains) R J w) := by
  have hj := h.large.beats
  have hl := lane_min P K d
  obtain ⟨hx, hx', hy, hy'⟩ := h.dominate
  have hf := h.factors
  have hw := h.headroom
  have hz : (src).z ∣ (src).U := dvd_mul_left _ _
  have hU : 0 < (src).U := Nat.mul_pos D.bpos D.zpos
  obtain ⟨X, i, b, hX, hi, hb, net⟩ := Stack.begin_frame src w M h.trivalent hn
    (by have := h.diagram; omega) hU hz (by rw [h.degree]; omega)
  let L := insert (Snapshot.sweepTable T₀) z.labels
  let allowed := Allowed F w ∪ (L : Set (Table F))
  let scale := max (3 + 2 * Stack.length F) z.scale
  have h₁ := net.widen (v := scale) (L' := allowed) (le_max_left ..)
    (Set.singleton_subset_iff.mpr (.inr (Finset.mem_insert_self ..)))
  have h₂ := z.transfer.widen (v := scale) (L' := allowed) (le_max_right ..)
    (Set.union_subset_union_right _ (Finset.subset_insert ..))
  have ht : Inside src Λ z.next z.budget D.z d (Λ).steps := by
    rw [show (Λ).steps = P.n * J from rfl]
    simpa only [zero_add] using z.inside
  have hh : z.next.scheme.h + (Λ).steps * (Λ).r = D.h := ht.height
  have hheight : D.h = (Λ).steps * (Λ).r + (J ^ 2 + R * J) := h.terminalHeight
  have hu : z.next.scheme.m ≤ (Λ).host := ht.upper
  have htop : (Λ).host + K * (D.h + 1) ≤ 2 * w := h.address.1
  have ha' : 2 ^ (g * J) ≤ 2 ^ (gains * J) := mono _ (by unfold result; omega)
  have hpoly := h.poly
  have hsize : D.h ≤ 2 ^ J := by
    have ht' : (src).h ≤ 2 ^ J := by omega
    exact ht'
  refine Regroup.transfer (k := J ^ 2) (l := lane P K d) (a := result P K d R)
    (name := name) (cap := budget) (discount := discount)
    hn hj (by omega) (by unfold result; omega) le_rfl le_rfl (by unfold result; omega)
    (by omega) (by omega) (by omega) ht.single (by omega) h.names ?_ h.degree.le
    (hsize.trans (hx'.trans (hy.trans ha'))) ?_ (ht.spans.trans (hy'.trans ha'))
    (ht.counters.trans (hy'.trans ha')) ?_ ?_ ?_ (z.width.trans (width h hc))
    L ?_ ?_ (h₁.comp h₂) i b hb hi ?_
  · have hd : d ≤ lanes := by unfold lane; omega
    exact ht.degree.trans (hd.trans (Nat.le_mul_of_pos_right _ (by omega)))
  · exact ht.bits.trans ((by omega : (Λ).code ≤ 2 ^ (g * J)).trans ha')
  · rw [show D.h - z.next.scheme.h = (Λ).steps * (Λ).r by omega]
    exact (dyad hu).trans h.hosts_bound.1
  · have ht' : z.budget.reach ≤ 2 ^ (lanes * J) :=
      (ht.origins.trans ((Nat.le_mul_of_pos_left _ (by decide : 0 < 3)).trans h.enough.origins)).trans_eq h.degree
    exact (Nat.mul_le_mul_right _ ht').trans hq
  · have hp : K ^ (P.n * J) * (Λ).start.load ≤ 2 ^ (lanes * J) := by
      rw [h.unit_load, ← mul_assoc, mul_comm _ 6]
      exact (growth P K d (by omega)).1
    exact (ht.load.trans hp).trans ((mono J (by omega)).trans (Nat.le_mul_of_pos_right _ D.bpos))
  · have sz := Finset.card_insert_le (Snapshot.sweepTable T₀) z.labels
    have hh' : z.labels.card ≤ (1 + (Λ).steps) * (Λ).small ^ K :=
      z.few.trans (Nat.mul_le_mul_right _ (Nat.le_add_left _ 1))
    have hl' : L.card ≤ w / 4 := by unfold L; omega
    exact hl'.trans (Nat.lt_two_pow_self (n := w / 4)).le
  · intro q hq'
    rcases Finset.mem_insert.mp hq' with rfl|hq'
    · change wd (word (Coloring.Format.addr (Stack.length F)).width) +
        wd (word (Coloring.Format.addr (Stack.length F)).width) ≤ w / 4
      rw [wd_word, Coloring.Format.width_addr]
      have he := dyad (show J + 1 ≤ lanes * J by nlinarith only [hj, hl])
      rw [pow_succ] at he
      omega
    · exact (z.small _ hq').trans h.enough.labels
  · rw [hX]
    refine le_trans ?_ h.cost
    exact Nat.add_le_add_right (Nat.add_le_add_left z.cost _) _

end Unification.OmegaNetworks.BatchDescent.Horizon
end

/-!
# Encoding the sequence of contractions

Choose the exponent for the number of lanes first. The reserve can
then be chosen arbitrarily large before setting the exponent charged
to short control records. A single sequence of circuits handles
every branch of the resulting weighted expansion.
-/

noncomputable section
namespace Unification.OmegaNetworks.BatchDescent
open Filter Horizon

variable {F : Type} [Field F] [Fintype F]

private theorem complete {x y : Wire} {S : Setup F x y} {P : Recipe F}
    {K d R B J M w : ℕ} (h : Fit P K d R B J M w S) (hd : 3 ≤ d)
    (q : Sequence F K 8 8 d d (P.b ^ J) (P.n * J) ((1 / 2) ^ J) P.C) :
    Nonempty (Completion S (limits P K d J M w S) (Stack.initialTemplate S w M).sweep
      (Stack.initialBudget S M) S.U S.z 8 8 d 0 (P.n * J) ((1 / 2) ^ J) P.C) := by
  let L := limits P K d J M w S
  have hz : S.z ∣ S.U := by rw [h.size]; exact dvd_mul_left _ _
  have hl : Stack.length F + 1 ≤ L.A := by
    have := h.factors
    have hx : 2 ^ J ≤ L.A := h.lanes.1.trans h.lanes.2
    omega
  have ht := Stack.first_inside S L M d h.enough hd rfl rfl hz hl
  have hσ : 0 ≤ L.σ := by change 0 ≤ (1 / 2 : ℝ) ^ J * M * S.count; positivity
  exact q.run h.enough hσ ht (by rw [zero_add]; exact le_rfl) h.size h.zpos (dvd_refl _) (dvd_refl _) le_rfl

theorem encoded_of_rules (ht : ¬Tagged.Hard F) (hgroup : SubroundRule F) (hreset : ResetRule F) :
    Encoded F := by
  obtain ⟨P, K, d, hK, hd, hH, seq⟩ := sequence_recipe ht hgroup hreset
  obtain ⟨C, hC⟩ := exists_nat_gt P.C
  let l := lane P K d
  refine ⟨P, 3 + 2 * C, 3 * l, l, by omega, ?_⟩
  intro Q R V _ hR _
  refine ⟨5 * result P K d R, ?_⟩
  intro B hB
  have hg : label P K d + 10 ≤ B := by unfold result at hB; omega
  filter_upwards [large P K d R B] with J hJ
  intro w z T hQ hV hh hz hv hlo hhi hwidth _ x y G M hn htri hsize hM hM'
  let D := P.dimensions w J z (R + J) Q V (2 ^ (l * J)) T hQ hV hh hz hv
  have hj := hJ.beats
  have hw : 100 ≤ w := by
    have hb : J ≤ B * J := Nat.le_mul_of_pos_left _ (by omega)
    have := (dyad (hj.trans hb)).trans hlo
    omega
  obtain ⟨hm, hp⟩ := Stack.hostCount hw hM hM'
  obtain ⟨e⟩ := Stack.name_exists (x := x) (y := y)
    (by omega : wd x + wd y ≤ M) ((le_max_right _ _).trans hm)
  let S := D.setup G e (cap P K J M D.copies) (P.group J)
  have hu : S.U ≤ w := by
    change P.b ^ J * D.z ≤ w
    rw [Recipe.dimensions_z]
    refine le_trans ?_ hwidth
    rw [← mul_assoc 16, mul_assoc (16 * 2 ^ (Q * J))]
    exact Nat.le_mul_of_pos_left _ (by positivity)
  have h : Fit P K d R B J M w S :=
    ⟨hJ, hK, hH, hg, rfl, rfl, D.zpos, hu, rfl, by change 2 * w ≤ _; omega,
      rfl, rfl, htri, hsize, hm, hp, hlo, hhi⟩
  obtain ⟨t⟩ := complete h hd (seq J (by omega))
  have hr : 2 ^ (l * J) * D.q ≤ 2 ^ (R * J) := by
    change 2 ^ (l * J) * 2 ^ (Q * J) ≤ _
    rw [← pow_add, ← add_mul]
    exact mono J (by omega)
  exact collected h hC.le hn hr t

end Unification.OmegaNetworks.BatchDescent
end
