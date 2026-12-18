-- SPDX-License-Identifier: Apache-2.0
-- Adapted to the local tensor and price definitions.
import Unification.OmegaNetworks.PriceCarry

open Unification.OmegaNetworks.Compression.Rounds

/-! # Admission fits the three boundary budgets -/

noncomputable section
namespace Unification.OmegaNetworks.Compression.Rounds.Contraction
open Assembly

theorem admission (d : ℕ) : ∃ j, ∀ {F : Type} [Field F] (D : Template F) (s : Plan)
    (z payload : ℕ) (x y : Wire) (p : Prices F) (r : ℕ), D.scheme.d ≤ d → D.scheme.m ≤ p.w →
    3 + 2 * D.scheme.ℓ ≤ (BoundaryScale.short D z payload r p) ^ j ∧
    entryCost D s z payload x y ≤ BoundaryScale.cost (x := x) (y := y) D z payload r p j := by
  let b := 10000 + 2 ^ d
  let k := 2 + b + 1
  refine ⟨k * 14, ?_⟩
  intro F _ D s z payload x y p r hd hm
  let A := BoundaryScale.short D z payload r p
  let B := BoundaryScale.long D z payload r p
  let C := BoundaryScale.outer D z payload p
  let u := 10000 + 2 ^ D.scheme.d + D.scheme.ℓ + D.count + payload
  have hb : 3 ≤ b := by unfold b; generalize 2 ^ d = n; omega
  have ha : 100 + D.scheme.ℓ + D.count + payload ≤ A := by
    unfold A BoundaryScale.short BoundaryScale.metadata BoundaryScale.base
    generalize 2 ^ D.scheme.e = i, 2 ^ r = j
    omega
  have hB : A + D.scheme.m ≤ B := by unfold B BoundaryScale.long; change _ ≤ 100 + p.w + _ + A; omega
  have hC : 100 + payload ≤ C := by unfold C BoundaryScale.outer; omega
  have hu : u ≤ A + b := by
    have hh := Nat.pow_le_pow_right (by decide : 0 < 2) hd
    unfold u b
    omega
  have powbound (N t : ℕ) (hN : 2 ≤ N) (ht : t ≤ 2 * N + b) : t ^ 14 ≤ N ^ (k * 14) := by
    rw [pow_mul]
    exact Nat.pow_le_pow_left (ht.trans (BoundaryScale.linear hN 2 b)) 14
  refine ⟨?_, (entry_cost D s z payload x y).trans ?_⟩
  · exact (Nat.le_self_pow (by decide : 14 ≠ 0) _).trans (powbound A _ (by omega) (by omega))
  · exact Nat.add_le_add (Nat.add_le_add
      (Nat.mul_le_mul_left _ (powbound B (u + D.scheme.m) (by omega) (by omega)))
      (Nat.mul_le_mul_left _ (powbound A u (by omega) (by omega))))
      (Nat.mul_le_mul_left _ (powbound C (100 + payload) (by omega) (by omega)))

end Unification.OmegaNetworks.Compression.Rounds.Contraction
end

/-! # Room for the final recovery addresses after a fixed sequence of reductions -/

noncomputable section
namespace Unification.OmegaNetworks.Compression.Rounds.Contraction
open Assembly

private theorem power_room {M K : ℕ} (hm : 2 ≤ M) (hk : 2 ≤ K) : M + K ≤ M ^ K := by
  have hp : 0 < M := by omega
  have ha : M ≤ M ^ (K - 1) := Nat.le_pow (by omega)
  have hb : K ≤ M ^ (K - 1) := by
    have := (Nat.lt_two_pow_self (n := K - 1)).trans_le (Nat.pow_le_pow_left hm _)
    omega
  calc
    _ ≤ M ^ (K - 1) * 2 := by omega
    _ ≤ M ^ (K - 1) * M := Nat.mul_le_mul_left _ hm
    _ = _ := by rw [← pow_succ, Nat.sub_add_cancel (by omega)]

private theorem capacity (l n m w : ℕ) (h : n + m + 2 * l + 1 ≤ w) :
    2 ^ l * (n * (2 ^ m + 2 ^ (m + l))) < 2 ^ w := by
  have hm : 2 ^ m ≤ 2 ^ (m + l) := Nat.pow_le_pow_right (by decide) (by omega)
  calc
    _ ≤ 2 ^ l * (n * (2 ^ (m + l) + 2 ^ (m + l))) := by gcongr
    _ = n * 2 ^ (l + (m + l) + 1) := by rw [pow_succ, pow_add 2 l]; ring
    _ < 2 ^ n * 2 ^ (l + (m + l) + 1) := Nat.mul_lt_mul_of_pos_right Nat.lt_two_pow_self (Nat.two_pow_pos _)
    _ ≤ _ := by rw [← pow_add]; exact Nat.pow_le_pow_right (by decide) (by omega)

variable {F : Type} [Field F] {x y : Wire} {D : Template F} {s : Plan} {T z payload r H d K l : ℕ}
  {p : Prices F} {L : ℝ}

theorem Result.address (q : Result (x := x) (y := y) (border D s z) s T L z payload p r H)
    (h : Requirements D s T L z payload p r d K) (hk : H + s.K + s.M + s.d + s.p + 2 * l + 10 ≤ K) :
    1 ≤ q.next.scheme.m ∧ q.next.scheme.m + q.next.scheme.d ≤ p.w ∧
    2 ^ l * ((max payload (q.next.scheme.h + Recovery.height s T) + 1)*
      (2 ^ q.next.scheme.m + 2 ^ (q.next.scheme.m + l))) < 2 ^ p.w := by
  have hv := (BoundaryScale.base_lower D z payload r).trans (BoundaryScale.lower D z payload r)
  have ht := (BoundaryScale.two D z payload r).trans (BoundaryScale.lower D z payload r)
  have hb := (power_room ht (show 2 ≤ K by omega)).trans h.small
  have hu := width_bits h.upper
  have hm : D.scheme.m ≤ q.next.scheme.m := q.growth.lower
  have hn : q.next.scheme.m ≤ D.scheme.m + s.n * r + s.K := q.growth.upper
  have hg : q.next.scheme.h + s.n * r = D.scheme.h := q.growth.height
  have hd := q.growth.degree
  have hw := h.address
  have := Nat.zero_le (2 ^ r)
  have := Nat.zero_le (2 ^ D.scheme.e)
  refine ⟨by omega, by omega, capacity _ _ _ _ ?_⟩
  unfold Recovery.height
  omega

end Unification.OmegaNetworks.Compression.Rounds.Contraction
end

/-!
# Label sizes after recovery

Each restored station references one attachment label. All further
metadata is polynomially bounded in the initial short dimensions.
-/

noncomputable section
namespace Unification.OmegaNetworks.Compression.Rounds.Contraction
open Assembly
variable {F : Type} [Field F] {x y : Wire} {D : Template F} {s : Plan}
  {T z payload r H : ℕ} {L : ℝ} {p : Prices F}

private theorem restored_size (q : Result (x:=x) (y:=y) (border D s z) s T L z payload p r H)
    (hs : s.Fits) (hz : 0 < z) (ht : T ≤ z * s.M) (hl : 0 ≤ L) :
    let X := Recovery.restored x y q.pack payload hs hz ht hl
    X.template.scheme.ℓ + X.template.count =
      2 * q.pack.ℓ + 2 * q.pack.k + 4 * 2 ^ q.pack.e * (6 + q.pack.e) + 26 := by
  let E := (Recovery.layer x y q.pack payload hs hz ht hl).template
  change (Merge.scheme E.scheme).ℓ + E.count = _
  rw [Merge.label_width]
  change (Restore.script q.pack.scheme).width + 2 ^ 3 * 3 + (Restore.script q.pack.scheme).width = _
  rw [Restore.script_width]
  simp only [pow_add, pow_one]
  ring

theorem restored_labels (s : Plan) (hs : s.Fits) (d H : ℕ) :
    ∃ j : ℕ, ∀ {F : Type} [Field F] {x y : Wire} {D : Template F} {T z payload r K : ℕ}
      {L : ℝ} {p : Prices F} (q : Result (x:=x) (y:=y) (border D s z) s T L z payload p r H)
      (h : Requirements D s T L z payload p r d K),
      let X := Recovery.restored x y q.pack payload hs h.unit h.upper (zero_le_one.trans h.positive)
      X.template.scheme.ℓ + X.template.count ≤
        j * (D.scheme.ℓ + D.count) + (BoundaryScale.base D z payload r) ^ j := by
  let C := 4 * H * (1 + 2 ^ d) + 2 + 2 * (2 + s.K) + 4 * (1 + H) * (7 + H) + 26
  let k := (3 + d + 1) * H + 2
  let j := 4 * H + k + C
  refine ⟨j, ?_⟩
  intro F _ x y D T z payload r K L p q h
  let X := BoundaryScale.base D z payload r
  let Y := D.scheme.ℓ + D.count
  have h2 : 2 ≤ X := BoundaryScale.two ..
  have hp : 0 < X := by omega
  have hK : 2 ≤ k := Nat.le_add_left ..
  have hx : 1 ≤ X ^ k := Nat.one_le_pow _ _ hp
  have hh := BoundaryScale.base_lower D z payload r
  have he := Nat.zero_le (2 ^ D.scheme.e)
  have hr := Nat.zero_le (2 ^ r)
  have hscale : ∀ c : ℕ, c ≤ c * X := fun c => Nat.le_mul_of_pos_right _ hp
  have hslots : q.pack.k ≤ (2 + s.K) * X := calc
    _ ≤ 1 + s.n * r + s.K := q.growth.stations
    _ ≤ 1 + X + s.K := by have := h.height; omega
    _ ≤ _ := by rw [add_mul]; have := hscale s.K; omega
  have hext : 2 ^ q.pack.e ≤ (1 + H) * X := calc
    _ ≤ 2 ^ D.scheme.e + H := q.growth.outer
    _ ≤ _ := by rw [add_mul]; have := hscale H; omega
  have hband : 6 + q.pack.e ≤ (7 + H) * X := by
    have := Nat.lt_two_pow_self (n:=q.pack.e)
    rw [add_mul] at hext ⊢
    omega
  have hprev : q.pack.ℓ ≤ H * (2 * Y + 2 * (1 + 2 ^ d)) + X ^ k := by
    have hl := (Nat.le_add_left q.pack.ℓ q.next.scheme.ℓ).trans q.growth.labels
    have hc := cut_length D s z
    change q.pack.ℓ ≤ H * ((inside D s z).scheme.ℓ + (border D s z).ℓ) + _ at hl
    rw [hc.1, hc.2.1] at hl
    refine hl.trans (Nat.add_le_add (Nat.mul_le_mul_left _ ?_) ?_)
    · have := Nat.pow_le_pow_right (by decide : 0 < 2) h.degree
      omega
    · have := Nat.pow_le_pow_left (BoundaryScale.origin (r:=r) (z:=z) (payload:=payload) (s:=s) h.degree) H
      rw [← pow_mul] at this
      exact this.trans (Nat.pow_le_pow_right hp (by omega))
  have hcost : C * X ^ k ≤ X ^ j := calc
    _ ≤ X ^ C * X ^ k := Nat.mul_le_mul_right _ (Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_left h2 _))
    _ = X ^ (C + k) := (pow_add ..).symm
    _ ≤ _ := Nat.pow_le_pow_right hp (by omega)
  have hl : X ≤ X ^ k := Nat.le_pow (by omega)
  have hh' : X ^ 2 ≤ X ^ k := Nat.pow_le_pow_right hp hK
  dsimp only
  rw [restored_size q hs h.unit h.upper (zero_le_one.trans h.positive)]
  calc
    _ ≤ 2 * (H * (2 * Y + 2 * (1 + 2 ^ d)) + X ^ k) + 2 * ((2 + s.K) * X) + 4 * ((1 + H) * X) * ((7 + H) * X) + 26 := by gcongr
    _ = 4 * H * Y + (4 * H * (1 + 2 ^ d) * 1 + 2 * X ^ k + 2 * (2 + s.K) * X + 4 * (1 + H) * (7 + H) * X ^ 2 + 26 * 1) := by ring
    _ ≤ 4 * H * Y + (4 * H * (1 + 2 ^ d) * X ^ k + 2 * X ^ k + 2 * (2 + s.K) * X ^ k + 4 * (1 + H) * (7 + H) * X ^ k + 26 * X ^ k) := by gcongr
    _ = 4 * H * Y + C * X ^ k := by unfold C; ring
    _ ≤ _ := Nat.add_le_add (Nat.mul_le_mul_right _ (by omega)) hcost

end Unification.OmegaNetworks.Compression.Rounds.Contraction
end

/-!
# Bounds on the three resources used by restoration

Span counts enter the cost per occurrence. Only their logarithms
enter the factor multiplying the number of exterior ports.
-/

noncomputable section
namespace Unification.OmegaNetworks.Compression.Rounds.Contraction
open Assembly BatchDescent.Phase

abbrev extra (s : Plan) := Restore.bits s.slots s.slots s.w

structure Sample (s : Plan) (d H : ℕ) where
  F : Type
  [field : Field F]
  x : Wire
  y : Wire
  D : Template F
  T : ℕ
  L : ℝ
  z : ℕ
  payload : ℕ
  p : Prices F
  r : ℕ
  K : ℕ
  h : Requirements D s T L z payload p r d K
  q : Result (x := x) (y := y) (border D s z) s T L z payload p r H

attribute [instance] Sample.field

namespace Sample
variable {s : Plan} {d H : ℕ}
local notation "I" => Sample s d H
variable (i : Sample s d H)

abbrev data := BoundaryScale.metadata i.D i.z i.payload i.r
abbrev fast := BoundaryScale.short i.D i.z i.payload i.r i.p
abbrev slow := BoundaryScale.long i.D i.z i.payload i.r i.p
abbrev outer := BoundaryScale.outer i.D i.z i.payload i.p
abbrev measure := Recovery.measure i.q.pack s i.T i.payload i.p
abbrev core := border i.D s i.z

theorem two : 2 ≤ i.outer := by unfold outer BoundaryScale.outer; omega
theorem small : i.outer ≤ i.fast := by
  have h := Nat.lt_two_pow_self (n := i.D.scheme.e)
  have := Nat.zero_le (2 ^ i.r)
  unfold outer BoundaryScale.outer fast BoundaryScale.short BoundaryScale.metadata BoundaryScale.base
  omega
theorem large : i.fast ≤ i.slow := Nat.le_add_left ..
theorem two_fast : 2 ≤ i.fast := i.two.trans i.small
theorem two_slow : 2 ≤ i.slow := i.two_fast.trans i.large

abbrev Fast (f : I → ℕ) := Poly fast f
abbrev Slow (f : I → ℕ) := Poly slow f
abbrev Outer (f : I → ℕ) := Poly outer f
variable {f : Sample s d H → ℕ}

theorem Fast.slow (h : Fast f) : Slow f := h.grow large
theorem Outer.fast (h : Outer f) : Fast f := h.grow small
theorem constant (j : ℕ) : Fast (fun _ : I => j) := Poly.const two_fast j
theorem body : Fast (fun i : I => i.fast) := Poly.of_le two_fast fun _ => le_rfl
theorem high : Slow (fun i : I => i.slow) := Poly.of_le two_slow fun _ => le_rfl
theorem fields : Fast (fun i : I => i.data) := body.mono fun _ => Nat.le_add_right ..

theorem old : Fast (fun i : I => short i.core i.r i.z i.payload) :=
  (fields.pow (BoundaryScale.charge d)).mono fun i => BoundaryScale.coded i.h.degree

private theorem oldBase : Fast (fun i : I => base i.core i.r i.z i.payload) :=
  old.mono fun i => by unfold short; omega

private theorem log_bound {a b c : ℕ} (h : 2 ^ a ≤ 2 ^ b + c) : a ≤ b + c := by
  apply (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
  rw [pow_add]
  refine h.trans ((Nat.add_le_add_left (Nat.le_mul_of_pos_left c (Nat.two_pow_pos b)) _).trans ?_)
  simpa only [mul_add, mul_one] using Nat.mul_le_mul_left (2 ^ b) (show 1 + c ≤ 2 ^ c by
    have := Nat.lt_two_pow_self (n := c)
    omega)

theorem exterior : Outer (fun i : I => i.measure.outer) := by
  let j := 1010 + 2 * s.d + 2 * s.p + 2 * s.M + extra s + s.K + H
  refine ⟨two, ⟨10 + j + 1, fun i => le_trans ?_ (BoundaryScale.linear i.two 10 j)⟩⟩
  have hh := i.q.growth.height
  have hw := width_bits i.h.upper
  have hk := i.q.growth.stations
  have he := log_bound i.q.growth.outer
  change i.q.next.scheme.h + s.n * i.r = i.D.scheme.h at hh
  change i.q.pack.k ≤ 1 + s.n * i.r + s.K at hk
  change i.q.pack.e ≤ i.D.scheme.e + H at he
  change 1000 + i.p.W + i.payload + (i.q.next.scheme.h + (s.d + s.p + Nat.clog 2 i.T)) + extra s +
    (max i.payload (i.q.next.scheme.h + (s.d + s.p + Nat.clog 2 i.T)) + 1) +
    (i.q.next.scheme.h + (i.q.pack.k + (1 + i.q.pack.e))) ≤ _
  unfold outer BoundaryScale.outer j
  omega

private theorem groups : Fast (fun i : I => 2 ^ i.r) := by
  refine fields.mono fun i => ?_
  have h := (BoundaryScale.base_lower i.D i.z i.payload i.r).trans (BoundaryScale.lower ..)
  have := Nat.zero_le (2 ^ i.D.scheme.e)
  unfold data
  omega

theorem copies : Fast (fun i : I => 2 ^ (s.n * i.r + s.K)) := by
  simpa only [pow_add, pow_mul'] using (groups.pow s.n).mul (constant (2 ^ s.K))

private theorem spans : Fast (fun i : I => 2 ^ i.q.pack.e) := by
  have h : Fast (fun i : I => 2 ^ i.D.scheme.e) := by
    refine fields.mono fun i => ?_
    have h := (BoundaryScale.base_lower i.D i.z i.payload i.r).trans (BoundaryScale.lower ..)
    have := Nat.zero_le (2 ^ i.r)
    unfold data
    omega
  exact (h.add (constant H)).mono (fun i => i.q.growth.outer)

private theorem stations : Fast (fun i : I => 2 ^ i.q.pack.k) := by
  refine ((constant (2 ^ 1)).exp_add copies).mono fun i => ?_
  rw [← add_assoc]
  exact Nat.pow_le_pow_right (by decide) i.q.growth.stations

private theorem labels : Fast (fun i : I => i.q.pack.ℓ + i.q.next.scheme.ℓ + i.q.next.count) := by
  have a : Fast (fun i : I => (inside i.D s i.z).scheme.ℓ + i.core.ℓ) := by
    refine old.mono fun i => ?_
    change _ ≤ base i.core i.r i.z i.payload + (inside i.D s i.z).scheme.ℓ + i.core.ℓ + _
    omega
  have b := (oldBase (s := s) (d := d) (H := H)).pow H
  refine ((((constant H).mul a).add b).add b).mono fun i => ?_
  rw [add_comm i.q.pack.ℓ]
  exact Nat.add_le_add i.q.growth.labels i.q.growth.counters

theorem controls : Fast (fun i : I => i.measure.short) := by
  have h : Fast (fun i : I => 2 ^ i.q.next.scheme.d) :=
    (constant (2 ^ H)).mono fun i => Nat.pow_le_pow_right (by decide) i.q.growth.degree
  have n : Fast (fun i : I => 2 ^ i.measure.n) := stations.exp_add ((constant (2 ^ 1)).exp_add spans)
  have c : Fast (fun i : I => Install.localCost (2 ^ i.measure.d + (2 + i.measure.d + i.measure.l))) := by
    refine (constant (Install.localCost (2 ^ H + (2 + H + extra s)))).mono fun i => ?_
    have e := i.q.growth.degree
    change Install.localCost (2 ^ i.q.next.scheme.d + (2 + i.q.next.scheme.d + extra s)) ≤ _
    unfold Install.localCost
    gcongr
  exact (((((exterior.fast.add labels).add h).add n).add (constant (2 ^ extra s))).add c)

theorem addresses : Slow (fun i : I => i.measure.long) := by
  have a : Slow (fun i : I => i.p.w + i.p.w ^ i.p.power) :=
    high.mono fun i => by unfold slow BoundaryScale.long; omega
  have b : Slow (fun i : I => i.measure.m) := by
    refine high.mono fun i => ?_
    have h := i.q.growth.upper
    change i.q.next.scheme.m ≤ i.D.scheme.m + s.n * i.r + s.K at h
    change i.q.next.scheme.m ≤ _
    have h₁ := i.h.address
    have h₂ := i.h.height
    have h₃ := i.h.room
    have h₄ := Nat.zero_le (i.p.w ^ i.p.power)
    unfold slow BoundaryScale.long BoundaryScale.short BoundaryScale.metadata BoundaryScale.base
    have h₅ := Nat.zero_le (2 ^ i.D.scheme.e)
    omega
  refine (((controls.slow.add b).add (b.add (constant (extra s)).slow)).add a).mono fun i => ?_
  unfold Restore.Measure.long
  rw [add_assoc _ i.measure.c.w]
  exact le_rfl

end Sample
end Unification.OmegaNetworks.Compression.Rounds.Contraction
end

/-! # One cost allowance for both the contractions and restoration -/

noncomputable section
namespace Unification.OmegaNetworks.Compression.Rounds.Contraction.Sample
open Assembly BatchDescent.Phase
variable {s : Plan} {d H : ℕ}
local notation "I" => Sample s d H

private theorem addr : Slow (fun i : I => 100 + i.p.w + i.p.w ^ i.p.power + i.p.W + short i.core i.r i.z i.payload) := by
  refine (high.add old.slow).mono fun i => ?_
  unfold slow BoundaryScale.long BoundaryScale.short
  omega

private theorem volume : Fast (fun i : I => short i.core i.r i.z i.payload + i.p.W) := by
  refine (old.add body).mono fun i => ?_
  unfold fast BoundaryScale.short
  omega

private theorem ports : Outer (fun i : I => 100 + i.payload + i.p.W) :=
  Poly.of_le two fun i => by unfold outer BoundaryScale.outer; omega

/-- The growth of the host count can be paid from the grouping size. -/
private theorem hosts (i : I) :
    2 ^ i.measure.m ≤ 2 ^ i.D.scheme.m * 2 ^ (s.n * i.r + s.K) ∧
      2 ^ (i.measure.m + i.measure.h) ≤ 2 ^ (i.D.scheme.m + i.D.scheme.h) * 2 ^ (s.n * i.r + s.K) := by
  have ha := i.q.growth.upper
  have hb := i.q.growth.height
  change i.measure.m ≤ i.D.scheme.m + s.n * i.r + s.K at ha
  change i.measure.h + s.n * i.r = i.D.scheme.h at hb
  constructor <;> rw [← pow_add] <;> exact Nat.pow_le_pow_right (by decide) (by omega)

theorem bounds (s : Plan) (d H J : ℕ) :
    ∃ j, ∀ i : Sample s d H,
      5 + (short i.core i.r i.z i.payload) ^ H + i.measure.short ^ J ≤ i.fast ^ j ∧
      size (x := i.x) (y := i.y) i.core i.p i.r i.z i.payload H + i.measure.budget i.x i.y J ≤
        BoundaryScale.cost (x := i.x) (y := i.y) i.D i.z i.payload i.r i.p j := by
  let g := copies (s := s) (d := d) (H := H)
  have c := controls (s := s) (d := d) (H := H)
  obtain ⟨a, ha⟩ := ((addr.pow H).add (g.slow.mul (addresses.pow J))).bound
  obtain ⟨b, hb⟩ := ((volume.pow H).add (g.mul (c.pow J))).bound
  obtain ⟨l, hl⟩ := (((ports (s := s) (d := d) (H := H)).pow H).add (exterior.pow J)).bound
  obtain ⟨k, hk⟩ := (((constant 5).add (old.pow H)).add (c.pow J)).bound
  let j := a + b + l + k
  refine ⟨j, fun i => ?_⟩
  have rr {X Y t : ℕ} (h : 2 ≤ Y) (f : X ≤ Y ^ t) (ht : t ≤ j) : X ≤ Y ^ j :=
    f.trans (Nat.pow_le_pow_right (by omega) ht)
  refine ⟨rr i.two_fast (hk i) (by unfold j; omega), ?_⟩
  have x := Nat.mul_le_mul_left (2 ^ i.D.scheme.m) (rr i.two_slow (ha i) (by unfold j; omega))
  have y := Nat.mul_le_mul_left (2 ^ (i.D.scheme.m + i.D.scheme.h)) (rr i.two_fast (hb i) (by unfold j; omega))
  have z := Nat.mul_le_mul_left (wd i.x + wd i.y) (rr i.two (hl i) (by unfold j; omega))
  have m := Nat.mul_le_mul_right (i.measure.long ^ J) i.hosts.1
  have b := Nat.mul_le_mul_right (i.measure.short ^ J) i.hosts.2
  rw [mul_add, ← mul_assoc] at x y
  rw [mul_add] at z
  change 2 ^ i.D.scheme.m * (100 + i.p.w + i.p.w ^ i.p.power + i.p.W + short i.core i.r i.z i.payload) ^ H +
    2 ^ (i.D.scheme.m + i.D.scheme.h) * (short i.core i.r i.z i.payload + i.p.W) ^ H +
    (wd i.x + wd i.y) * (100 + i.payload + i.p.W) ^ H + _ ≤
    2 ^ i.D.scheme.m * i.slow ^ j + 2 ^ (i.D.scheme.m + i.D.scheme.h) * i.fast ^ j + (wd i.x + wd i.y) * i.outer ^ j
  unfold Restore.Measure.budget
  omega

end Unification.OmegaNetworks.Compression.Rounds.Contraction.Sample
end

/-!
# Restarting after local concentration

Compose admission, reduction of the core, and reassembly of the frozen
border. This is a transformation of the complete weighted state space.
The dictionaries and capacity limits are shared by all summands.
-/

noncomputable section
namespace Unification.OmegaNetworks.Compression.Rounds.Contraction
open Assembly
open scoped Classical

theorem restarts {k : Type} [Field k] {s : Plan} (hs : s.Fits)
    (q : Block k s.c 3 s.b s.n s.e s.K s.ρ s.loss) (d : ℕ) : ∃ K, 0 < K ∧ Restarts k s d K := by
  obtain ⟨a, ha⟩ := admission d
  obtain ⟨H, _, red⟩ := reduce hs q d
  obtain ⟨J, hJ⟩ := Recovery.run
  obtain ⟨b, hb⟩ := Sample.bounds s d H J
  obtain ⟨c, hc⟩ := restored_labels s hs d H
  let K := a + b + c + BoundaryScale.charge d * H + H + s.K + s.M + s.d + s.p + 2 * extra s + 15
  refine ⟨K, by unfold K; omega, ?_⟩
  intro F _ _ _ x y D T L z payload p r h
  have hz : 0 < s.b * z := Nat.mul_pos q.unit h.unit
  have hT : 0 < T := (Nat.mul_pos hz (pow_pos (show 0 < s.D by have := s.two hs; omega) _)).trans_le h.lower
  have hL := zero_le_one.trans h.positive
  obtain ⟨hfour, hsmall, hupper⟩ := h.pass (H := H) (by unfold K; omega)
  let A := border D s z
  obtain ⟨v⟩ := red F (x := x) (y := y) A T L z payload p r
    h.positive h.unit h.lower h.upper h.height h.room h.slack h.degree rfl h.single h.alphabet hfour hsmall hupper
  obtain ⟨hpos, hdeg, hprice⟩ := v.address (l := extra s) h (by unfold K; omega)
  obtain ⟨E, he, endStage⟩ := hJ x y v.pack payload hs h.unit h.upper hL p hpos hdeg hprice
  let X := Recovery.restored x y v.pack payload hs h.unit h.upper hL
  let Y := Recovery.measure v.pack s T payload p
  let B := BoundaryScale.short D z payload r p
  let S := BoundaryScale.cost (x := x) (y := y) D z payload r p
  let M := short A r z payload
  let menu := insert (entryLabel D) (v.keys ∪ E)
  let i : Sample s d H := ⟨F, x, y, D, T, L, z, payload, p, r, K, h, v⟩
  have raised {j : ℕ} (hj : j ≤ K) : B ^ j ≤ B ^ K :=
    Nat.pow_le_pow_right ((by decide : 0 < 2).trans_le i.two_fast) hj
  have h₁ := ha D s z payload x y p r h.degree (by have := h.address; omega)
  have h₂ := hb i
  have u₁ : 3 + 2 * D.scheme.ℓ ≤ B ^ K := h₁.1.trans (raised (by unfold K; omega))
  have u₂ : 5 + M ^ H + Y.short ^ J ≤ B ^ K := h₂.1.trans (raised (by unfold K; omega))
  have few : menu.card ≤ B ^ K := by
    have hs := Finset.card_insert_le (entryLabel D) (v.keys ∪ E)
    have hu := Finset.card_union_le v.keys E
    have hv : v.keys.card ≤ M ^ H := v.few
    unfold menu
    omega
  have f := (entry_transfer (x := x) (y := y) (payload := payload) hs hz h.positive hT h.single).widen
    (L' := ↑menu) u₁ (Set.singleton_subset_iff.mpr (Finset.mem_insert_self ..))
  have g := v.transfer.widen (L' := ↑menu) (show M ^ H ≤ B ^ K by omega)
    (fun _ ht => Finset.mem_insert_of_mem (Finset.mem_union_left _ ht))
  have e := endStage (C := ↑menu) (show 3 ≤ B ^ K by omega)
    (fun _ ht => Finset.mem_insert_of_mem (Finset.mem_union_right _ ht))
    (show Y.short ^ J ≤ B ^ K by omega)
  have cost : S a + S b ≤ S K :=
    BoundaryScale.plus.trans (BoundaryScale.increasing (by unfold K; omega))
  have net := (f.comp (g.comp e)).mono ((Nat.add_le_add h₁.2 h₂.2).trans cost)
  have st := Recovery.stable x y v.pack payload hs h.unit h.upper hL
  have low : D.scheme.m ≤ v.next.scheme.m := v.growth.lower
  have high : v.next.scheme.m ≤ D.scheme.m + s.n * r + s.K := v.growth.upper
  have height : v.next.scheme.h + s.n * r = D.scheme.h := v.growth.height
  refine ⟨⟨X, st.1, st.2, low.trans (Nat.le_add_right ..), ?_, height, le_rfl, rfl, rfl, ?_, ?_, menu, few, net⟩⟩
  · change v.next.scheme.m + extra s + v.next.scheme.h ≤ _
    unfold K
    omega
  · change v.next.scheme.h + (s.d + s.p + Nat.clog 2 T) ≤ v.next.scheme.h + s.d + s.p + Nat.clog 2 T
    omega
  · refine (hc v h).trans ?_
    have hk : c ≤ K := by unfold K; omega
    exact Nat.add_le_add (Nat.mul_le_mul_right _ hk)
      (Nat.pow_le_pow_right ((by decide : 0 < 2).trans_le (BoundaryScale.two ..)) hk)

end Unification.OmegaNetworks.Compression.Rounds.Contraction
end

/-! # Shared parameters of a contraction with its border attached -/

noncomputable section
namespace Unification.OmegaNetworks.Compression.Rounds.Contraction.Beat
open Packing Assembly Assembly.History
open scoped Classical

variable {F : Type} [Field F] {x y : Wire} {T : Template F}
    (Q : Gadget F) (A : Attachment T) (L : BorderLimit F x y)
    (v : ℕ) (hv : 0 < v) (z Δ C B r : ℕ)

abbrev k := BatchDescent.Beat.k Δ
abbrev b := BatchDescent.Beat.b Q
abbrev gain := BatchDescent.Beat.gain Δ
def e := Nat.clog 2 (gain Δ * B)
def copies := B * gain Δ * B
def c := Nat.clog 2 (copies Δ B * z + 1)

abbrev meter := Template.Meter.bounded (c z Δ B) (1 / (L.denom : ℝ)) (1 / (2 : ℝ) ^ L.discount)

abbrev book (Q : Gadget F) (_A : Attachment T) (v : ℕ) (hv : 0 < v) (z B : ℕ) :=
  Book.make T.scheme Q v hv T.order (Finset.range (B * z + 1))
abbrev cap := (book Q A v hv z B).overhead (e Δ B) + 2 ^ (e Δ B) * T.scheme.ℓ
abbrev raw := T.after (T.scheme.h - r) Δ C (book Q A v hv z B) (e Δ B)
  (cap Q A v hv z Δ B) (meter L z Δ B)
abbrev next := (raw Q A L v hv z Δ C B r).sweep
abbrev slots := T.scheme.h - (T.scheme.h - r) + A.k
abbrev out := A.transport (next Q A L v hv z Δ C B r) (slots A r)

end Unification.OmegaNetworks.Compression.Rounds.Contraction.Beat
end

/-! # Separating short metadata costs from wide exterior transfers -/

noncomputable section
namespace Unification.OmegaNetworks.Compression.Rounds.Contraction.Beat
open Packing Assembly Assembly.History Coloring
open scoped Classical
variable {F : Type} [Field F] {x y : Wire} {T : Template F}
    (Q : Gadget F) (A : Attachment T) (L : BorderLimit F x y)
    (v : ℕ) (hv : 0 < v) (z Δ C B r : ℕ) (p : Prices F)

local notation "a" => (T.scheme.h - r)
local notation "n" => (T.scheme.h - a)
local notation "m" => T.scheme.m
local notation "d" => T.scheme.d
local notation "Y" => next Q A L v hv z Δ C B r
local notation "M" => book Q A v hv z B
local notation "𝓔" => e Δ B
local notation "𝓒" => cap Q A v hv z Δ B
local notation "𝓚" => meter L z Δ B
local notation "q" => ((d + 1) * n)

abbrev target := A.shrink Y (slots A r) (copies Δ B)
abbrev input := A.format.pair (T.Candidate a (b Q))
abbrev headed := A.format.pair (T.Headed a (b Q) Δ C)
abbrev requests := A.Requests Y (slots A r) (d + 1)
def precision (T : Template F) (Δ C r : ℕ) :=
  let g := T.scheme.h - r
  T.size g + 2 ^ (Window.Tile.radius T.scheme.d + (T.scheme.h - g + 1)) + 2 ^ (T.degree g Δ C)

def prepareCost (Q : Gadget F) (T : Template F) (r : ℕ) (p : Prices F) :=
  let g := T.scheme.h - r
  let u := BatchDescent.Beat.parcel T r
  let v := BatchDescent.Beat.labels T r
  T.prepareCost g (b Q) u (p.fee (T.scheme.m + (T.scheme.d + 1) * (T.scheme.h - g)) u)
    v (p.fee (T.scheme.m + T.scheme.d) v)

def firstCost := 1000 * ((input Q A r).width + (headed Q A Δ C r).width) +
  prepareCost Q T r p + T.headedCost a (b Q) Δ C (BatchDescent.Beat.profile Q)
def secondCost :=
  let t := BatchDescent.Beat.walk Q T r
  A.groupedCost a (b Q) Δ C M 𝓔 𝓒 𝓚 t (p.fee (m + d) t) (precision T Δ C r)
def rebuildCost :=
  let u := 2 ^ d * m + 2 ^ T.scheme.h * A.ℓ
  let t := (Attachment.Inspect.Packet m d (d + 1) a (A.bundle Y (slots A r) (d + 1))).width
  A.rebuildCost Y (slots A r) (d + 1) u (p.fee (m + d) u) t (p.fee ((Y).scheme.m + (Y).scheme.d) t)

def issueWidth := T.issueWidth a (b Q) Δ C M 𝓔 𝓒 𝓚 (A.Supplement a 𝓔)
def arity := T.arity a (b Q) + BatchDescent.Beat.markWidth Q T r +
  issueWidth Q A L v hv z Δ C B r + 2 * (Y).scheme.ℓ + A.rebuildWidth Y (slots A r) (d + 1)
def range := (d + 1) * n + T.degree a Δ C + n + 1

end Unification.OmegaNetworks.Compression.Rounds.Contraction.Beat
end

/-! # Grouping and matching with a retained border -/

noncomputable section
namespace Unification.OmegaNetworks.Compression.Rounds.Contraction.Beat
open Packing Assembly
open scoped Classical

variable {F : Type} [Field F] {x y : Wire} {T : Template F} {Q : Gadget F}
  {A : Attachment T} {L : BorderLimit F x y} {P : Bound} {p : Prices F}
  {r v z payload d B K H Δ C : ℕ} {σ : ℝ}
  (h : Input A L P p r Q.b (Q.b * v) v z payload d B K H σ)

local notation "a" => (T.scheme.h - r)
local notation "X" => frame A L (Q.b * v) z payload Δ C P

include h in
theorem pos : 0 < v := h.zpos.trans_le h.vpos

include h in
theorem cost_pos : 0 < P.load :=
  (Nat.cast_pos.mpr (Nat.mul_pos Q.pos (pos h))).trans_le h.load

include h in
theorem slack_pos : 0 ≤ σ := by
  have := cost_pos h
  exact nonneg_of_mul_nonneg_left (le_trans (by positivity) h.slack) (by positivity)

include h in
theorem enough (hK : 2 ^ (k Δ) ≤ K) : k Δ ≤ T.scheme.h - a := by
  rw [Nat.sub_sub_self h.group]
  exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp (hK.trans h.room)

include h in
theorem slack (hK : 2 ^ (k Δ) ≤ K) (v : ℕ) (hv : v ≤ 2 ^ T.scheme.m) :
    (2 : ℝ) ^ (k Δ) * P.load * (v * 2 ^ a : ℕ) ≤ σ := by
  have := cost_pos h
  apply le_of_mul_le_mul_right _ (show (0 : ℝ) < 2 ^ r by positivity)
  apply le_trans _ h.slack
  push_cast
  rw [mul_assoc, mul_assoc (v : ℝ), ← pow_add, Nat.sub_add_cancel h.group, pow_add]
  gcongr
  · exact_mod_cast hK
  · exact_mod_cast hv

variable (q : (frame A L (Q.b * v) z payload Δ C P).state)

abbrev Poll := T.Selection a (Nat.sub_le _ _) (b Q) (k Δ) P.load Δ C q.val.q.core σ
  (Nat.mul_pos Q.pos (pos h))

theorem elect (hd : 0 < Δ) (hc : Δ ≤ C) (hk : 2 ^ (k Δ) ≤ K) : Nonempty (Poll h q) := by
  have hv : Fintype.card q.val.G.V ≤ 2 ^ T.scheme.m := by
    simpa using Fintype.card_le_of_injective _ q.val.q.core.post.host.injective
  exact T.selection a (Nat.sub_le _ _) (b Q) (k Δ) P.load Δ C q.val.q.core σ _
    hd (hd.trans_le hc) (BatchDescent.Beat.positive Δ) (enough h hk)
    (cost_pos h) q.property.1.bounded (BatchDescent.Beat.bins Δ) (slack h hk _ hv) (by simp [h.full])

abbrev Ticket := T.Branch Q a (Nat.sub_le _ _) (b Q) (k Δ) P.load Δ C v σ (Nat.mul_pos Q.pos (pos h))

def ticket (s : Poll h q) (i : s.choices) : Ticket (Δ := Δ) (C := C) h where
  T := q.val.T
  x := q.val.a
  y := q.val.b
  L := q.val.L
  G := q.val.G
  r := q.val.raw.1
  p := q.val.q.core
  s := s
  i := i
  v := ((Classical.choice q.property.1.live, 0), ⟨0, 0⟩)

end Unification.OmegaNetworks.Compression.Rounds.Contraction.Beat
end

/-! # Core budgets for a contraction with a retained border -/

noncomputable section
namespace Unification.OmegaNetworks.Compression.Rounds.Contraction.Beat
open Packing Assembly
open scoped Classical

variable {F : Type} [Field F] {x y : Wire} {T : Template F} {Q : Gadget F}
  {A : Attachment T} {L : BorderLimit F x y} {P : Bound} {p : Prices F}
  {r v z payload d B K H Δ C : ℕ} {σ : ℝ}
  (h : Input A L P p r Q.b (Q.b * v) v z payload d B K H σ)
  (q : (frame A L (Q.b * v) z payload Δ C P).state) (s : Poll h q) (i : s.choices)
  (hd : 0 < Δ) (hc : Δ ≤ C)

local notation "t" => ticket h q s i
local notation "hb" => BatchDescent.Beat.choices Q
local notation "G" => Template.Branch.layout t hc
local notation "St" => Template.Branch.state t hb
local notation "M" => book Q A v (pos h) z B

include hd in
theorem estimates :
    (G).Bounded ((4 * Δ) ^ 900) ((4 * C) ^ 900) (gain Δ * P.load) ∧
    ((G).X : ℝ) ≤ Q.ratio * P.width + (L.total + σ) ∧
    q.val.G.Preserves G ∧ ((G).mass : ℝ) ≤ P.mass + 2 * P.width := by
  obtain ⟨bounds, width, preserve, mass, _⟩ :=
    (t).estimates hc hd (slack_pos h) (cost_pos h).le q.property.1.bounded
  refine ⟨⟨bounds.1, bounds.2.1, ?_⟩, ?_, preserve, ?_⟩
  · intro u j
    refine (bounds.2.2 u j).trans ?_
    simp only [gain, BatchDescent.Beat.gain, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, mul_assoc]
    have := cost_pos h
    gcongr; norm_num
  · exact width.trans (add_le_add (mul_le_mul_of_nonneg_left q.property.1.width Q.ratio_bounds.1)
      (add_le_add_left q.property.1.total _))
  · rw [mass, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
    exact add_le_add q.property.1.mass (mul_le_mul_of_nonneg_left q.property.1.width (by norm_num))

include hd in
theorem mass : (G).mass ≤ q.val.L.cap := by
  rw [q.property.1.cap]
  exact Nat.cast_le.mp ((estimates h q s i hd hc).2.2.2.trans h.history)

include hd in
theorem room : (St).Room (e Δ B) := by
  apply (t).room hb hd (cost_pos h).le q.property.1.bounded _ q.property.1.span
  have hh := Nat.le_pow_clog (by decide : 1 < 2) (gain Δ * B)
  have hv : gain Δ * B * z ≤ 2 ^ (e Δ B) * v := Nat.mul_le_mul hh h.vpos
  calc
    _ = (gain Δ : ℝ) * P.load := by simp only [gain, BatchDescent.Beat.gain, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
    _ ≤ (gain Δ : ℝ) * (B * z) := mul_le_mul_of_nonneg_left h.ceiling (Nat.cast_nonneg _)
    _ ≤ _ := by rw [← mul_assoc]; exact_mod_cast hv

local notation "rm" => room h q s i hd

theorem ready : (t).Ready hb hc M rm (cap Q A v (pos h) z Δ B) := by
  apply (t).direct hb hc hd M rm q.property.1.neutral
  intro j
  exact History.Book.represent T.scheme Q v (pos h) T.order (Finset.range (B * z + 1))
    (Finset.mem_range.mpr (Nat.lt_succ_of_le (size_bound h q j)))

include hd in
theorem valid : (meter L z Δ B).Valid G :=
  valid_of_charge h q (gain Δ) G (mass h q s i hd hc) (estimates h q s i hd hc).1.2.2

end Unification.OmegaNetworks.Compression.Rounds.Contraction.Beat
end

/-! # The core and frozen border of a selected contraction -/

noncomputable section
namespace Unification.OmegaNetworks.Compression.Rounds.Contraction.Beat
open Packing Assembly
open scoped Classical

variable {F : Type} [Field F] {x y : Wire} {T : Template F} {Q : Gadget F}
  {A : Attachment T} {L : BorderLimit F x y} {P : Bound} {p : Prices F}
  {r v z payload d B K H Δ C : ℕ} {σ : ℝ}
  (h : Input A L P p r Q.b (Q.b * v) v z payload d B K H σ)
  (q : (frame A L (Q.b * v) z payload Δ C P).state) (s : Poll h q) (i : s.choices)
  (hd : 0 < Δ) (hc : Δ ≤ C)

local notation "t" => ticket h q s i
local notation "hb" => BatchDescent.Beat.choices Q
local notation "G" => Template.Branch.layout t hc
local notation "M" => book Q A v (pos h) z B
local notation "rm" => room h q s i hd
local notation "𝓚" => meter L z Δ B
local notation "𝓒" => cap Q A v (pos h) z Δ B
local notation "Y" => raw Q A L v (pos h) z Δ C B r
local notation "U" => out Q A L v (pos h) z Δ C B r

abbrev query : A.Query Y (slots A r) (T.scheme.d + 1) := A.query M 𝓒 𝓚 hb hc t rm q.val.raw.2
abbrev posted : (Y).Encodes (query h q s i hd hc).fresh G := (t).encodes hb hc M rm 𝓒 𝓚 hd (ready h q s i hd hc) (valid h q s i hd hc)

local notation "S" => query h q s i hd hc
local notation "E" => posted h q s i hd hc

theorem active : Attachment.Relocation.WriteActive E (S).active := by
  intro x j
  exact ((t).board hb).live_at M rm 𝓒 hc ((t).s.canonical_live hb (t).i (t).v) x j

theorem moves : (S).R.Moves q.val.q E (A.newSlot t q.val.q.slot) :=
  A.grouped_moves t M _ 𝓒 𝓚 hc hb hd rm (ready h q s i hd hc) (valid h q s i hd hc) q.val.q rfl

theorem agrees : (S).M.Agrees q.val.q.core.post.toPresentation (E).post.toPresentation :=
  (t).move_agrees hb hc M rm 𝓒 (ready h q s i hd hc)

local notation "hm" => moves h q s i hd hc
local notation "ha" => active h q s i hd hc
local notation "hx" => agrees h q s i hd hc

def result := (S).apply hm ha hx (show (Y).full = true from h.full)

theorem fits : (result h q s i hd hc).Fits payload := (S).fits hm ha hx (show (Y).full = true from h.full) q.property.2

theorem spare : A.Sparse (Y).sweep (slots A r) (copies Δ B) (result h q s i hd hc).raw := by
  obtain ⟨δ, hδ, hl, hb'⟩ := charges h q (gain Δ) G (estimates h q s i hd hc).1.2.2
  exact (S).spare hm ha hx (show (Y).full = true from h.full) hδ hl hb'

theorem exterior (l : Unification.OmegaNetworks.slots x ⊕ Unification.OmegaNetworks.slots y) :
    let a := ((result h q s i hd hc).q.pres.boundary l).val
    let b := (q.val.q.pres.boundary l).val
    (S).sweep.R.kept q.val.raw a.1.1 = some b.1.1 ∧ a.1.2 = A.outer (Y).sweep b.1.2 ∧ a.2.val = b.2.val :=
  (S).exterior hm ha hx (show (Y).full = true from h.full) l

end Unification.OmegaNetworks.Compression.Rounds.Contraction.Beat
end

/-! # Retaining the entire original frame during selector validation -/

noncomputable section
namespace Unification.OmegaNetworks.Compression.Rounds.Contraction.Beat
open Packing Assembly Coloring
open scoped Classical

variable {F : Type} [Field F] {x y : Wire} {T : Template F} {Q : Gadget F}
  {A : Attachment T} {L : BorderLimit F x y} {P : Bound} {p : Prices F}
  {r v z payload d B K H Δ C : ℕ} {σ : ℝ}
  (h : Input A L P p r Q.b (Q.b * v) v z payload d B K H σ)

local notation "a" => (T.scheme.h - r)
local notation "n" => (T.scheme.h - a)
local notation "X" => frame A L (Q.b * v) z payload Δ C P
local notation "Z" => T.Candidate a (b Q)
local notation "D" => Attachment.payload x y payload T.scheme.m
local notation "Mid" => Format.pair (headed Q A Δ C r) D
local notation "Pr" => BatchDescent.Beat.profile Q

variable (hd : 0 < Δ) (hc : Δ ≤ C) (hk : 2 ^ (k Δ) ≤ K)
    (hs : range (T := T) Δ C r ≤ T.scheme.m)

include h hk hs in
theorem address (j : ℕ) (lo : T.scheme.m ≤ j) (hi : j ≤ T.scheme.m + range (T := T) Δ C r) :
    1 ≤ j ∧ j ≤ p.w := by
  have hh := h.upper
  have := (BatchDescent.Beat.positive Δ).trans (enough h hk)
  unfold range at *
  omega

variable (s : ∀ q : (frame A L (Q.b * v) z payload Δ C P).state, Poll h q)

def start (i : (X).state) (l : (Z).obj) (u : Val x) (w : Val y) : (Mid).obj :=
  ((i.val.raw, T.headed a (Nat.sub_le ..) (b Q) Δ C Q
    (T.prepared a (Nat.sub_le ..) (b Q) (k Δ) P.load Δ C (i.val.raw.1, l))), i.val.data i.property.2 u w)

include hk hs in
theorem first {u : ℕ} {W : Set (Table F)} (hu : 3 ≤ u)
    (fit : arity Q A L v (pos h) z Δ C B r ≤ u)
    (keys : (T.keys a (b Q) (k Δ) P.load Δ C : Set _) ⊆ W) (mark : T.markTable a (b Q) ∈ W) :
    Computes F u W ((X).port.pair Z) Mid
      (fun t : ((X).state × (Z).obj) × Val x × Val y => ((X).encode t.1.1 t.2.1 t.2.2, t.1.2))
      (fun t => start (Q := Q) (r := r) t.1.1 t.1.2 t.2.1 t.2.2)
      (fun t => if (((s t.1.1).selector (BatchDescent.Beat.choices Q)).read t.1.2).isSome then 1 else 0)
      (firstCost Q A Δ C r p + 200 * (D).width) := by
  let A₀ := (A.port x y payload).pair Z
  let A₁ := (T.format.pair (A.port x y payload)).pair Z
  let A₂ := (T.Headed a (b Q) Δ C).pair (T.scheme.format.pair (A.port x y payload))
  let I := ((X).state × (Z).obj) × Val x × Val y
  let load : A₀.obj → A₁.obj := fun x => ((x.1.1.1, x.1), x.2)
  let save : A₂.obj → (Mid).obj := fun x => ((x.2.2.1, x.1), x.2.2.2)
  have hload : Circuit F A₀ A₁ load (A₀.width + 2 * A₁.width) :=
    Circuit.project (Sum.elim (Sum.elim (Sum.inl ∘ Sum.inl ∘ Sum.inl) Sum.inl) Sum.inr)
      (by rintro x ((i|i)|i) <;> rfl)
  have hsave : Circuit F A₂ Mid save (A₂.width + 2 * (Mid).width) :=
    Circuit.project (Sum.elim (Sum.elim (Sum.inr ∘ Sum.inr ∘ Sum.inl) Sum.inl) (Sum.inr ∘ Sum.inr ∘ Sum.inr))
      (by rintro x ((i|i)|i) <;> rfl)
  let E (t : I) : A₀.obj := ((X).encode t.1.1 t.2.1 t.2.2, t.1.2)
  have h₁ := Computes.of_map (L := W) (x := E) (Map.circuit hu hload) (fun _ => rfl)
  have hpos := (BatchDescent.Beat.positive Δ).trans (enough h hk)
  have hb := address h hk hs (T.scheme.m + (T.scheme.d + 1) * n) (Nat.le_add_right ..) (by unfold range; omega)
  have hj : T.scheme.m + T.scheme.d ≤ T.scheme.m + (T.scheme.d + 1) * n :=
    Nat.add_le_add_left ((Nat.le_succ _).trans (Nat.le_mul_of_pos_right _ hpos)) _
  have hm := address h hk hs (T.scheme.m + T.scheme.d) (Nat.le_add_right ..) (by unfold range; omega)
  unfold arity at fit
  have ar : BatchDescent.Beat.markWidth Q T r ≤ u := by omega
  have hp : 4 * Q.b ≤ 2 ^ Pr := (Nat.le_add_left ..).trans Nat.lt_two_pow_self.le
  have hs' := T.start_net Q a (Nat.sub_le ..) (b Q) (k Δ) P.load Δ C (A.port x y payload)
    hu hpos (p.access hu hb.1 hb.2 (BatchDescent.Beat.parcel T r)) le_rfl
    (p.access hu hm.1 hm.2 (BatchDescent.Beat.labels T r)) le_rfl (by omega) keys ar mark
    Pr (Nat.le_add_right ..) hp (load ∘ E) (fun i => i.1.1.val.q.core.reciprocal)
  have all := (h₁.comp hs').comp (Computes.of_map (Map.circuit hu hsave) (fun _ => rfl))
  simp only [one_mul, mul_one] at all
  obtain ⟨f, hf, he⟩ := all
  refine ⟨f, hf.mono ?_, fun i t => (he i t).trans ?_⟩
  · unfold firstCost prepareCost
    simp only [A₀, A₁, A₂, input, headed, Attachment.port, Attachment.format, Format.width_pair, Template.format]
    omega
  · have hw := (s i.1.1).valid_eq (BatchDescent.Beat.choices Q) i.1.2
    change (@ite F (start (Q := Q) (r := r) i.1.1 i.1.2 i.2.1 i.2.2 = t) (Classical.propDecidable _) (T.valid a (b Q) Q
      (T.prepared a (Nat.sub_le ..) (b Q) (k Δ) P.load Δ C (i.1.1.val.raw.1, i.1.2))) 0) = _
    rw [hw]
    dsimp only
    cases ((s i.1.1).selector (BatchDescent.Beat.choices Q)).read i.1.2 <;> rfl

end Unification.OmegaNetworks.Compression.Rounds.Contraction.Beat
end

/-! # Effect of the contraction on the expansion and its invariants -/

noncomputable section
namespace Unification.OmegaNetworks.Compression.Rounds.Contraction.Beat
open Packing Assembly
open scoped Classical

variable {F : Type} [Field F] {x y : Wire} {T : Template F} {Q : Gadget F}
  {A : Attachment T} {L : BorderLimit F x y} {P : Bound} {p : Prices F}
  {r v z payload d B K H Δ C : ℕ} {σ : ℝ}
  (h : Input A L P p r Q.b (Q.b * v) v z payload d B K H σ)
  (q : (frame A L (Q.b * v) z payload Δ C P).state) (s : Poll h q)
  (hd : 0 < Δ) (hc : Δ ≤ C)

theorem expands (x' : Val x) (y' : Val y) :
    ∑ i : s.choices, (query h q s i hd hc).sweep_weight * (result h q s i hd hc).diagram.eval x' y' =
      q.val.diagram.eval x' y' := by
  let G (i : s.choices) : Diagram F q.val.a q.val.b := ((ticket h q s i).layout hc).diagram
  have he (a b) : ∑ i, (G i).eval a b = q.val.G.diagram.eval a b :=
    s.group.eval_contract s.matching Q (q.val.G.regroup _ (Nat.sub_le _ _)).units (pos h) a b
  refine Eq.trans ?_ (q.val.Z.attach_sum q.val.G.diagram G he x' y')
  refine Finset.sum_congr rfl fun i _ => ?_
  exact (q.val.Z.attach_factor (posted h q s i hd hc).post.toPresentation x' y').symm

variable (i : s.choices)
local notation "t" => ticket h q s i
local notation "G" => Template.Branch.layout t hc
local notation "N" => next Q A L v (pos h) z Δ C B r
local notation "U" => out Q A L v (pos h) z Δ C B r
local notation "V" => target Q A L v (pos h) z Δ C B r
local notation "X" => result h q s i hd hc

set_option maxHeartbeats 400000 in
theorem preserved (hΔ : 3 ≤ Δ) (hg : gain Δ ≤ K) :
    Ready (A.transport (raw Q A L v (pos h) z Δ C B r).sweep (slots A r)) L z (Δ ^ degreePower) (C ^ degreePower) (after L P K Q.ratio 1 σ) X := by
  have env := estimates h q s i hd hc
  have bounds := env.1
  have width := env.2.1
  have stayed := env.2.2.1
  have mass := env.2.2.2
  have ha := q.property.1
  let post := posted h q s i hd hc
  let root := query h q s i hd hc
  have live : Nonempty (G).V := ⟨((t).v.1.1, (t).v.2)⟩
  have low : ∀ j, v ≤ post.post.toPresentation.borderWidth j :=
    (ready h q s i hd hc).floor (fun j => (Nat.le_mul_of_pos_left _ Q.pos).trans (ha.span j))
  refine moved_ready q.val root G q.val.q post _ (moves h q s i hd hc) (active h q s i hd hc)
    (agrees h q s i hd hc) (show (raw Q A L v (pos h) z Δ C B r).full = true from h.full)
    ha live ?_ low stayed ⟨?_, ?_, ?_⟩ ?_ mass
  · intro he
    have hit : Δ ^ 1 < Δ ^ degreePower := Nat.pow_lt_pow_right (by omega) (by decide)
    exact (not_lt_of_ge he (hΔ.trans_lt (by rw [pow_one] at hit; exact hit))).elim
  · exact fun j => (bounds.1 j).trans (Reduction.power_growth hΔ 900 degreePower rfl)
  · exact fun j => (bounds.2.1 j).trans (Reduction.power_growth (hΔ.trans hc) 900 degreePower rfl)
  · intro u j
    change (G).load u j ≤ (K : ℝ) * P.load
    exact (bounds.2.2 u j).trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hg) (cost_pos h).le)
  · change ((G).X : ℝ) ≤ Q.ratio * P.width + 1 * (L.total + σ)
    rw [one_mul]
    exact width

end Unification.OmegaNetworks.Compression.Rounds.Contraction.Beat
end

/-! # Issuing the history and frozen-seat requests, and extracting scalar factors -/

noncomputable section
namespace Unification.OmegaNetworks.Compression.Rounds.Contraction.Beat
open Packing Assembly Coloring
open scoped Classical

variable {F : Type} [Field F] {x y : Wire} {T : Template F} {Q : Gadget F}
  {A : Attachment T} {L : BorderLimit F x y} {P : Bound} {p : Prices F}
  {r v z payload d B K H Δ C : ℕ} {σ : ℝ}
  (h : Input A L P p r Q.b (Q.b * v) v z payload d B K H σ)
  (s : ∀ q : (frame A L (Q.b * v) z payload Δ C P).state, Poll h q)
  (hd : 0 < Δ) (hc : Δ ≤ C) (hk : 2 ^ (k Δ) ≤ K) (hs : range (T := T) Δ C r ≤ T.scheme.m)

local notation "a" => (T.scheme.h - r)
local notation "n" => (T.scheme.h - a)
local notation "hb" => BatchDescent.Beat.choices Q
local notation "M" => book Q A v (pos h) z B
local notation "𝓒" => cap Q A v (pos h) z Δ B
local notation "𝓚" => meter L z Δ B
local notation "Y" => raw Q A L v (pos h) z Δ C B r
local notation "N" => next Q A L v (pos h) z Δ C B r
local notation "k'" => slots A r
local notation "p'" => (T.scheme.d + 1)

abbrev Path := Σ q : (frame A L (Q.b * v) z payload Δ C P).state, (s q).choices

def mid (i : Path h s) : (headed Q A Δ C r).obj := (i.1.val.raw, (ticket h i.1 (s i.1) i.2).head hb)

abbrev issued (i : Path h s) := query h i.1 (s i.1) i.2 hd hc

include hk hs in
theorem second : ∃ gate : Table F, Processor.arity gate = issueWidth Q A L v (pos h) z Δ C B r ∧
    ∀ {u : ℕ} {W : Set (Table F)}, 3 ≤ u → arity Q A L v (pos h) z Δ C B r ≤ u →
    gate ∈ W → BatchDescent.Snapshot.sweepTable Y ∈ W →
    Computes F u W (headed Q A Δ C r) (requests Q A L v (pos h) z Δ C B r)
      (mid h s) (fun i => (issued h s hd hc i).sweep.requests)
      (fun i => (issued h s hd hc i).sweep_weight)
      (secondCost Q A L v (pos h) z Δ C B r p + A.sweepCost Y k' p') := by
  let q (i : Path h s) := ticket h i.1 (s i.1) i.2
  let rm (i : Path h s) := room h i.1 (s i.1) i.2 hd
  obtain ⟨gate, hw, hnet⟩ := A.grouped_net M 𝓒 𝓚 hb hc q rm (fun i => i.1.val.raw.2)
    (fun i => ready h i.1 (s i.1) i.2 hd hc)
  refine ⟨gate, hw, ?_⟩
  intro u W hu fit hg hgate
  let l := precision T Δ C r
  have hl : T.size a ≤ l := (Nat.le_add_right ..).trans (Nat.le_add_right ..)
  have hh : 2 ^ (Window.Tile.radius T.scheme.d + (n + 1)) ≤ l :=
    (Nat.le_add_left ..).trans (Nat.le_add_right ..)
  have hq : 2 ^ (T.degree a Δ C) ≤ l := Nat.le_add_left ..
  unfold arity at fit
  have hi : issueWidth Q A L v (pos h) z Δ C B r ≤ u := by omega
  have he : 2 * (N).scheme.ℓ ≤ u := by omega
  have hn := (BatchDescent.Beat.positive Δ).trans (enough h hk)
  have hd' : T.scheme.d ≤ (T.scheme.d + 1) * n := (Nat.le_succ _).trans (Nat.le_mul_of_pos_right _ hn)
  have ha := address h hk hs (T.scheme.m + T.scheme.d) (Nat.le_add_right ..) (by unfold range; omega)
  have out := hnet hu hg hi (p.access hu ha.1 ha.2 (BatchDescent.Beat.walk Q T r)) le_rfl hl hh hq
  have run := out.comp (Attachment.Query.sweep_net (issued h s hd hc) hu he hgate)
  simp only [one_mul] at run
  exact run

end Unification.OmegaNetworks.Compression.Rounds.Contraction.Beat
end

/-! # Applying the common border decoder to a contraction -/

noncomputable section
namespace Unification.OmegaNetworks.Compression.Rounds.Contraction.Beat
open Packing Assembly Coloring BatchDescent.Trail
open scoped Classical

variable {F : Type} [Field F] {x y : Wire} {T : Template F} {Q : Gadget F}
  {A : Attachment T} {L : BorderLimit F x y} {P : Bound} {p : Prices F}
  {r v z payload d B K H Δ C : ℕ} {σ : ℝ}
  (h : Input A L P p r Q.b (Q.b * v) v z payload d B K H σ)
  (s : ∀ q : (frame A L (Q.b * v) z payload Δ C P).state, Poll h q)
  (hd : 0 < Δ) (hc : Δ ≤ C) (hk : 2 ^ (k Δ) ≤ K) (hs : range (T := T) Δ C r ≤ T.scheme.m)

local notation "a" => (T.scheme.h - r)
local notation "n" => (T.scheme.h - a)
local notation "N" => next Q A L v (pos h) z Δ C B r
local notation "k'" => slots A r
local notation "p'" => (T.scheme.d + 1)
local notation "self" => hop T.scheme.d none

abbrev swept (i : Path h s) := (issued h s hd hc i).sweep
abbrev moved (i : Path h s) := result h i.1 (s i.1) i.2 hd hc

private def step (d : ℕ) (i : Coloring.B (d + 1)) : Option (Coloring.B d) :=
  if h : i.val < 2 ^ d then some ⟨i.val, h⟩ else none

private theorem nav (i : Path h s) (j : Coloring.B (N).scheme.m) (l : Coloring.B p') :
    (swept h s hd hc i).M.nav j l =
      (step T.scheme.d l).elim (T.parent a j) (T.nav (swept h s hd hc i).old.1 (T.parent a j)) := by
  change subroundNav (U := (N).scheme) (T.parent a) i.1.val.raw.1.1 j l = _
  unfold subroundNav step
  split <;> rfl

private theorem parent (i : Path h s) (j : Coloring.B (N).scheme.m) :
    (swept h s hd hc i).M.nav j self = (swept h s hd hc i).R.parent j :=
  nav_hop (U := (N).scheme) (T.parent a) i.1.val.raw.1.1 j none

include hk hs in
theorem rebuild {u : ℕ} {W : Set (Table F)} (hu : 3 ≤ u)
    (fit : arity Q A L v (pos h) z Δ C B r ≤ u)
    (allow : A.rebuildGate N k' p' self ∈ W) :
    Computes F u W (requests Q A L v (pos h) z Δ C B r) (A.transport N k').format
      (fun i => (swept h s hd hc i).requests) (fun i => (swept h s hd hc i).result)
      (fun _ => 1) (rebuildCost Q A L v (pos h) z Δ C B r p) := by
  have hn := (BatchDescent.Beat.positive Δ).trans (enough h hk)
  have hd' : T.scheme.d ≤ (T.scheme.d + 1) * n := (Nat.le_succ _).trans (Nat.le_mul_of_pos_right _ hn)
  have old := address h hk hs (T.scheme.m + T.scheme.d) (Nat.le_add_right ..) (by unfold range; omega)
  have fresh := address h hk hs (T.scheme.m + (n + 1) + T.degree a Δ C) (by omega) (by unfold range; omega)
  have hf : A.rebuildWidth N k' p' ≤ u := (Nat.le_add_left ..).trans fit
  exact Attachment.Query.rebuild_net hu (Nat.sub_le ..) (p.access hu old.1 old.2 _) le_rfl
    (p.access hu fresh.1 fresh.2 _) le_rfl (T.parent a) (step T.scheme.d) (swept h s hd hc) self
    (nav h s hd hc) (fun i => i.1.val.q.core.reciprocal)
    (fun i => (posted h i.1 (s i.1) i.2 hd hc).reciprocal)
    (parent h s hd hc) hf allow

end Unification.OmegaNetworks.Compression.Rounds.Contraction.Beat
end

/-! # A common selector for contractions of different attached networks -/

noncomputable section
namespace Unification.OmegaNetworks.Compression.Rounds.Contraction.Beat
open Packing Assembly Coloring
open scoped Classical

variable {F : Type} [Field F] {x y : Wire} {T : Template F} {Q : Gadget F}
  {A : Attachment T} {L : BorderLimit F x y} {P : Bound} {p : Prices F}
  {r v z payload d B K H Δ C : ℕ} {σ : ℝ}
  (h : Input A L P p r Q.b (Q.b * v) v z payload d B K H σ)

abbrev stage (Δ C : ℕ) :=
  interim A (raw Q A L v (pos h) z Δ C B r).sweep (slots A r) (copies Δ B) L v z payload
    (Δ ^ degreePower) (C ^ degreePower) (after L P K Q.ratio 1 σ)

variable (s : ∀ q : (frame A L (Q.b * v) z payload Δ C P).state, Poll h q)
  (hd : 0 < Δ) (hc : Δ ≤ C) (hΔ : 3 ≤ Δ) (hg : gain Δ ≤ K)

local notation "a" => (T.scheme.h - r)
local notation "X" => frame A L (Q.b * v) z payload Δ C P
local notation "Y" => stage h Δ C
local notation "Z" => T.Candidate a (b Q)

def selected : Selected X Y Z where
  choice q := (s q).choices
  index q := (s q).selector (BatchDescent.Beat.choices Q)
  next q i := ⟨result h q (s q) i hd hc, ⟨preserved h q (s q) hd hc i hΔ hg, spare h q (s q) i hd hc⟩,
    fits h q (s q) i hd hc⟩
  scalar q i := (query h q (s q) i hd hc).sweep_weight
  expands q x y := (expands h q (s q) hd hc x y).symm

abbrev CaseBit := Path h s × Val x × Val y

def oldBits (i : CaseBit h s) := i.1.1.val.data i.1.1.property.2 i.2.1 i.2.2

def output (i : CaseBit h s) :=
  let j := i.1
  let q := result h j.1 (s j.1) j.2 hd hc
  (q.raw, q.data (fits h j.1 (s j.1) j.2 hd hc) i.2.1 i.2.2)

theorem start_at (i : CaseBit h s) :
    start (Q := Q) (r := r) i.1.1 (((s i.1.1).selector (BatchDescent.Beat.choices Q)).write i.1.2) i.2.1 i.2.2 =
      (mid h s i.1, oldBits h s i) :=
  Prod.ext (Prod.ext rfl ((ticket h i.1.1 (s i.1.1) i.1.2).headed_eq (BatchDescent.Beat.choices Q))) rfl

end Unification.OmegaNetworks.Compression.Rounds.Contraction.Beat
end

/-! # Description size in a contraction with a retained border -/

noncomputable section
namespace Unification.OmegaNetworks.Compression.Rounds.Contraction.Beat
open Assembly History Packing Case Coloring
open scoped Classical

variable {κ : Type} [Field κ] (Q : Gadget κ) (Δ C d B : ℕ)
local notation "I" => Case κ Q.b d B
local notation "E" => e Δ B

abbrev plan (i : I) := raw (Q.extend i.F) i.A i.L i.v i.positive i.z Δ C B i.r
abbrev fresh (i : I) := (plan Q Δ C d B i).sweep
abbrev pack (i : I) := target (Q.extend i.F) i.A i.L i.v i.positive i.z Δ C B i.r
abbrev menu (i : I) := book (Q.extend i.F) i.A i.v i.positive i.z B
abbrev added (i : I) := (Post.headerFmt (i.T.degree i.a Δ C) E (menu Q d B i).d).width +
  (menu Q d B i).overhead E

private theorem log_bound (x y z : ℕ) (h : z ≤ (x + 1) * (1 + y)) :
    Nat.clog 2 z ≤ x + Nat.clog 2 (1 + y) := by
  apply (Nat.clog_le_iff_le_pow (by decide)).mpr
  rw [pow_add]
  exact h.trans (Nat.mul_le_mul Nat.lt_two_pow_self (Nat.le_pow_clog (by decide) _))

theorem meter_bound : Base (fun i : I => (meter i.L i.z Δ B).count) := by
  refine (base_const 3).mul (((base_const (copies Δ B)).add units).mono fun i => ?_)
  exact log_bound _ _ _ (by simp only [add_mul, mul_add, one_mul, mul_one]; omega)

def maxDegree := (d + Nat.clog 2 ((4 * C) ^ 300) + 1) * 3

theorem child_degree (i : I) : i.T.degree i.a Δ C ≤ maxDegree C d := by
  simp only [Template.degree, Template.bound, i.h.full, ↓reduceIte]
  exact Nat.mul_le_mul_right 3 (Nat.add_le_add_right (Nat.add_le_add i.h.degree (min_le_right ..)) 1)

theorem child_slots : Base (fun i : I => 2 ^ i.T.degree i.a Δ C) :=
  (base_const (2 ^ maxDegree C d)).mono fun i => Nat.pow_le_pow_right (by decide) (child_degree Q Δ C d B i)

theorem child_factor : Base (fun i : I => 2 ^ (i.n + 1)) := tiles.exp_add (base_const (2 ^ 1))
theorem place_factor : Base (fun i : I => 2 ^ slots i.A i.r) := tiles.exp_add stations
theorem hop_factor : Base (fun i : I => 2 ^ (i.T.scheme.d + 1)) := Case.slots.exp_add (base_const (2 ^ 1))

private theorem length_bound : Base (fun i : I => (menu Q d B i).d) := by
  refine ((base_const (B + 4)).add units).mono fun i => ?_
  change Nat.clog 2 ((Finset.range (B * i.z + 1)).card + 3) ≤ _
  rw [Finset.card_range]
  exact log_bound _ _ _ (by simp only [add_mul, mul_add, one_mul, mul_one]; omega)

private theorem role_bound : Base (fun i : I => Kind.width i.T.scheme (Q.extend i.F) (i.T.scheme.e + 2)) := by
  have h : Base (fun i : I => 1 + (Fintype.card (Role Q) + 2 ^ (i.T.scheme.e + 2))) :=
    (base_const 1).add ((base_const _).add (spans.exp_add (base_const (2 ^ 2))))
  refine ((h.add (base_const 1)).clog).mono fun i => ?_
  simp only [Kind.width, Kind.Small, Fintype.card_sum, Fintype.card_fin, Dense.used, i.h.single, pow_zero]
  rfl

private theorem overhead_bound : Base (fun i : I => (menu Q d B i).overhead E) := by
  have he : Base (fun _ : I => 2 ^ E) := base_const _
  have hs : Base (fun i : I => 2 ^ (menu Q d B i).s) :=
    (spans.exp_add (base_const (2 ^ 2))).exp_add (base_const (2 ^ Nat.clog 2 (Q.b + 1)))
  have hd := length_bound Q d B
  have hr := role_bound Q d B
  have hl : Base (fun i : I => Dense.used (i.T.scheme.ℓ + Kind.width i.T.scheme (Q.extend i.F) (i.T.scheme.e + 2))) := by
    refine (hr.add lengths).mono fun i => ?_
    rw [add_assoc 1]
    exact log_bound _ _ _ (by simp only [add_mul, mul_add, one_mul, mul_one]; omega)
  have hw := (he.mul hd).add (he.mul ((base_const 1).add
    ((base_const 0).add (hs.mul ((base_const 1).add ((base_const E).add hd))))))
  refine ((hw.add (he.mul hl)).add (he.mul hr)).mono fun i => ?_
  rw [Book.overhead, Post.bookkeeping, Dense.overhead, width_code]

theorem added_bound : Base (added Q Δ C d B) := by
  have hd := (child_slots Q Δ C d B).of_exp
  have core := Width.pair (Width.addr hd) (Width.addr (base_const E))
  have bit : Base (fun _ : I => Format.bit.width) := base_const _
  have row := Width.pair (Width.addr (length_bound Q d B)) (Width.pair bit (Width.pair bit core))
  exact (Width.pair bit (Width.vec (base_const (2 ^ E)) row)).add (overhead_bound Q Δ d B)

theorem bits_eq (i : I) : (plan Q Δ C d B i).scheme.ℓ = added Q Δ C d B i + 2 ^ E * i.T.scheme.ℓ := by
  change (Post.record _ _ _ (.addr _)).width = _
  simp only [added, cap, Post.record, Post.headerFmt, Format.width_pair, Format.width_addr, add_assoc]

theorem child_bound : Child (plan Q Δ C d B) (fun i => i.n + 1) where
  extent _ := Nat.sub_le ..
  allocation _ := le_rfl
  growth := (child_factor Q d B).short
  single _ := rfl
  spans := short_const (2 ^ E)
  neighbors := (child_slots Q Δ C d B).short
  bits := ((added_bound Q Δ C d B).short.add ((short_const (2 ^ E)).mul Case.bits)).mono
    fun i => (bits_eq Q Δ C d B i).le
  count := (meter_bound Q Δ d B).short

theorem fresh_bound : Child (fresh Q Δ C d B) (fun i => i.n + 1) := by
  obtain ⟨a, b, c, d, e, f, g, h⟩ := child_bound Q Δ C d B
  exact ⟨a, b, c, d, e, f, g, h⟩

end Unification.OmegaNetworks.Compression.Rounds.Contraction.Beat
end

/-! # Exterior transfer in one beat -/

noncomputable section
namespace Unification.OmegaNetworks.Compression.Rounds.Contraction.Beat
open Packing
variable {κ : Type} [Field κ] (Q : Gadget κ) (Δ C d B : ℕ)

theorem carryWidth_bound : Case.Short (fun i : Case κ Q.b d B =>
    i.A.carryWidth (fresh Q Δ C d B i) (slots i.A i.r) (i.n + 1) i.payload) :=
  (fresh_bound Q Δ C d B).carryWidth (place_factor Q d B).short (child_factor Q d B).short

theorem carrySize_bound : Case.Total (fun i : Case κ Q.b d B =>
    i.A.carryCost (fresh Q Δ C d B i) (slots i.A i.r) (i.T.scheme.d + 1) (i.n + 1)
      i.x i.y i.payload i.p) :=
  (fresh_bound Q Δ C d B).carryCost (place_factor Q d B).short (hop_factor Q d B).short
    (child_factor Q d B).short

end Unification.OmegaNetworks.Compression.Rounds.Contraction.Beat
end

/-! # Linear dependence on the length of old contraction labels -/

noncomputable section
namespace Unification.OmegaNetworks.Compression.Rounds.Contraction.Beat
open Assembly Packing Case

variable {κ : Type} [Field κ] (Q : Gadget κ) (Δ C d B : ℕ)
local notation "I" => Case κ Q.b d B
local notation "Y" => fresh Q Δ C d B
local notation "E" => e Δ B
local notation "N" => copies Δ B

private def links (i : I) :=
  2 ^ (slots i.A i.r) * (1 + i.A.k + 2 ^ max i.A.e E * (2 + i.T.degree i.a Δ C + slots i.A i.r + max i.A.e E))

private theorem links_bound : Base (links Q Δ C d B) := by
  have q := place_factor Q d B
  have t := Width.expMax (ports : Base (fun i : I => _)) (base_const (2 ^ E))
  have d := (child_slots Q Δ C d B).of_exp
  exact q.mul (((base_const 1).add stations.of_exp).add
    (t.mul ((((base_const 2).add d).add q.of_exp).add t.of_exp)))

theorem labels_bound : ∃ H : ℕ, ∀ i : I,
    (Y i).scheme.ℓ + (pack Q Δ C d B i).ℓ ≤ H * (i.T.scheme.ℓ + i.A.ℓ) + i.base ^ H := by
  obtain ⟨j, hj⟩ := (((base_const 2).mul (added_bound Q Δ C d B)).add (links_bound Q Δ C d B)).bound
  let H := j + 2 * 2 ^ E + N
  refine ⟨H, fun i => ?_⟩
  have h₁ : 2 * 2 ^ E * i.T.scheme.ℓ + N * i.A.ℓ ≤ H * (i.T.scheme.ℓ + i.A.ℓ) := by
    rw [mul_add]
    exact Nat.add_le_add (Nat.mul_le_mul_right _ ((Nat.le_add_left ..).trans (Nat.le_add_right ..)))
      (Nat.mul_le_mul_right _ (Nat.le_add_left ..))
  have h₂ : 2 * added Q Δ C d B i + links Q Δ C d B i ≤ i.base ^ H :=
    (hj i).trans (Nat.pow_le_pow_right (lt_of_lt_of_le (by decide) i.base_two)
      ((Nat.le_add_right ..).trans (Nat.le_add_right ..)))
  have he : (pack Q Δ C d B i).ℓ = (Y i).scheme.ℓ + N * i.A.ℓ + links Q Δ C d B i :=
    i.A.short_width (Y i) _ N
  have hh : (Y i).scheme.ℓ = _ := bits_eq Q Δ C d B i
  rw [he, hh]
  rw [mul_assoc] at h₁
  omega

theorem range_bound : Short (fun i : I => range (T := i.T) Δ C i.r) :=
  (((hop_factor Q d B).short.of_exp.mul tiles.short.of_exp).add
    (child_slots Q Δ C d B).short.of_exp |>.add tiles.short.of_exp).add (short_const 1)

theorem shrinkWidth_bound : Short (fun i : I => i.A.shrinkWidth (Y i) (slots i.A i.r) N) :=
  (fresh_bound Q Δ C d B).shrinkWidth (place_factor Q d B).short N

theorem rebuildCost_bound : Cost (fun i : I =>
    rebuildCost (Q.extend i.F) i.A i.L i.v i.positive i.z Δ C B i.r i.p) :=
  (fresh_bound Q Δ C d B).rebuildCost (place_factor Q d B).short (hop_factor Q d B).short

theorem sweepCost_bound : Cost (fun i : I =>
    i.A.sweepCost (plan Q Δ C d B i) (slots i.A i.r) (i.T.scheme.d + 1)) :=
  (child_bound Q Δ C d B).sweepCost (place_factor Q d B).short (hop_factor Q d B).short

end Unification.OmegaNetworks.Compression.Rounds.Contraction.Beat
end
