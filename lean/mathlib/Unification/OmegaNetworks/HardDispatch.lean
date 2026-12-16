-- SPDX-License-Identifier: Apache-2.0
-- Adapted to the local network namespace and list estimates.
import Unification.OmegaNetworks.HardCapacity
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Reading encoded symbols at a worker

Nonloop bits have no private assignments. For each such bit invert
the numbering of its unordered endpoint pair. Read the leg starting
at the worker, unless the worker is the relay, in which case the
other endpoint supplies the unique leg.
-/

noncomputable section
namespace Unification.OmegaNetworks.Diagonal.Links

variable {R n : ℕ} {M : Type} [Fintype M] (src dst : M → Fin R)
  (serial : Numbering src dst)

def token (e : M) (he : src e ≠ dst e) : Virtual (count src dst) :=
  if h : src e < dst e then
    ⟨⟨(src e, dst e), h⟩, (serial _ _).symm ⟨e, .inl ⟨rfl, rfl⟩⟩⟩
  else
    ⟨⟨(dst e, src e), lt_of_le_of_ne (le_of_not_gt h) he.symm⟩,
      (serial _ _).symm ⟨e, .inr ⟨rfl, rfl⟩⟩⟩

private theorem port_token (e : M) (he : src e ≠ dst e) :
    ports src dst serial (.inl (token src dst serial e he)) = e := by
  change edge src dst serial (.inl (token src dst serial e he)) = _
  unfold token
  split <;> simp [edge]

theorem sees_token (e : M) (he : src e ≠ dst e) (u : Fin R) (hu : src e = u ∨ dst e = u) :
    sees u (token src dst serial e he).1 := by
  unfold token
  split <;> simp only [sees] <;> grind

variable {q : Fin R → Fin R → ℕ}

def endpointLeg (b : Virtual q) (u : Fin R) (h : sees u b.1) : Leg q :=
  if hv : u ≠ via b then ⟨b, u, h, hv⟩
  else if hu : u = b.1.val.1 then ⟨b, b.1.val.2, .inr rfl, by grind [sees]⟩
  else ⟨b, b.1.val.1, .inl rfl, by grind⟩

private theorem at_endpoint_eq (b : Virtual q) (u : Fin R) (h : sees u b.1) :
    (at_endpoint b u h).choose = endpointLeg b u h := by
  have aux (l : Leg q) (hl : l.1 = b) (hi : sees u (link l)) :
      l = endpointLeg b u h := by
    have hi' := (incident l u).mp hi
    rcases l with ⟨c, v, hv, hne⟩
    change c = b at hl
    subst c
    change u = v ∨ u = via b at hi'
    unfold endpointLeg
    split_ifs <;> congr 2 <;> grind [sees]
  exact aux _ (at_endpoint b u h).choose_spec.1 (at_endpoint b u h).choose_spec.2

variable (hq : ∀ u, ∑ v, count src dst u v ≤ n / 64) (hn : 64 * R ^ 2 ≤ n)

def location (u : Fin R) (e : M) (he : src e ≠ dst e) (hu : src e = u ∨ dst e = u) : Fin (n / 4) :=
  address (slot (count_symm src dst) hq hn
    (endpointLeg (token src dst serial e he) u (sees_token src dst serial e he u hu)))

theorem read_location (u : Fin R) (t : Fin (n / 4) → Bool) (x : ∀ v, Private src dst v → Bool)
    (e : M) (he : src e ≠ dst e) (hu : src e = u ∨ dst e = u) :
    assignments src dst serial (receive (count_symm src dst) hq hn u t, x) e =
      t (location src dst serial hq hn u e he hu) := by
  have hp := (ports src dst serial).symm_apply_eq.mpr (port_token src dst serial e he).symm
  unfold assignments
  simp only [Equiv.trans_apply, Equiv.arrowCongr_apply, Function.comp_apply, Equiv.refl_apply, hp]
  change receive (count_symm src dst) hq hn u t (token src dst serial e he) = _
  rw [receive, dite_eq_left (sees_token src dst serial e he u hu), at_endpoint_eq]
  rfl

end Unification.OmegaNetworks.Diagonal.Links

namespace Unification.OmegaNetworks.Diagonal.Encoded
open Classical
variable {R n : ℕ} {M : Type} [Fintype M] (src dst : M → Fin R)
  (alph : M → Type) (w : M → ℕ) (code : ∀ e, alph e ↪ (Fin (w e) → Bool))

local notation "S" => left src dst w
local notation "D" => right src dst w

theorem private_empty (u : Fin R) : IsEmpty (Links.Private S D u) := by
  have : IsEmpty (Links.Between S D u u) := by
    refine ⟨fun ⟨b, h⟩ => b.1.2 ?_⟩
    rcases h with h | h <;> exact h.1.trans h.2.symm
  rw [Links.Private, Links.count, Fintype.card_eq_zero]
  infer_instance

variable (hd : ∀ u, ∑ e ∈ Finset.univ.filter
  (fun e => src e ≠ dst e ∧ (src e = u ∨ dst e = u)), w e ≤ n / 64) (hn : 64 * R ^ 2 ≤ n)
  (serial : Links.Numbering (left src dst w) (right src dst w))

include hd in
theorem count_bound (u : Fin R) : ∑ v, Links.count S D u v ≤ n / 64 :=
  (Links.count_le S D u).trans ((load src dst w u).le.trans (hd u))

def location (u : Fin R) (b : Bits src dst w) (hu : S b = u ∨ D b = u) : Fin (n / 4) := by
  have he : S b ≠ D b := b.1.property
  exact Links.location S D serial (count_bound src dst w hd) hn u b he hu

/-- Compare every bit of a shared symbol with its physical input address. -/
def receives (u : Fin R) (t : Fin (n / 4) → Bool) (z : Local src dst alph u) : Prop :=
  ∀ (e : Shared src dst) (he : src e.val = u ∨ dst e.val = u) (j : Fin (w e.val)),
    code e.val (z ⟨e.val, he⟩) j =
      t (location src dst w hd hn serial u ⟨e, j⟩ he)

variable [DecidableEq M] [∀ e, Fintype (alph e)] {F : Type} [Field F]

/-- Once relay equality and unused-wire pins have been checked,
only the local symbols remain to be summed. -/
theorem worker_eq (g : Fin R → (∀ e, alph e) → F) (u : Fin R) (t : Fin (n / 4) → Bool) :
    worker src dst alph w code hd hn g serial u t =
      if Links.valid (Links.count_symm S D) (count_bound src dst w hd) hn u t then
        ∑ z : Local src dst alph u,
          if receives src dst alph w code hd hn serial u t z then localize src dst alph g u z else 0
      else 0 := by
  have := private_empty src dst w u
  have he (x : ∀ v, Links.Private S D v → Bool) (z : Local src dst alph u) :
      agrees src dst alph w code u
        (Links.assignments S D serial
          (Links.receive (Links.count_symm S D) (count_bound src dst w hd) hn u t, x)) z ↔
        receives src dst alph w code hd hn serial u t z := by
    unfold agrees receives location
    apply forall_congr'
    intro e
    apply forall_congr'
    intro h
    apply forall_congr'
    intro j
    rw [Links.read_location S D serial _ hn u t x (⟨e, j⟩ : Bits src dst w) e.property h]
  unfold worker Links.worker Links.site Links.tally
  rw [Fintype.sum_unique]
  simp only [bitSite, he]

end Unification.OmegaNetworks.Diagonal.Encoded
end

/-!
# Realizing the public report checks

A class total needs two inequalities and comparing against each
candidate cut needs one. The offsets resolve ties by the first index.
-/

noncomputable section
namespace Unification.OmegaNetworks.Diagonal.Expansion

open Classical Processor Finset
variable {F : Type} [Field F] {n h r d v : ℕ} (A : Expansion F n h) (hn : 2 ≤ n)

private theorem first_iff (s : Fin n → ℕ) (i : Fin n) :
    i = first hn s ↔ ∀ j, s i < s j + if i ≤ j then 1 else 0 := by
  constructor
  · rintro rfl j
    have := first_spec hn s j
    split_ifs <;> omega
  · intro h
    have h₁ := h (first hn s)
    have h₂ := first_spec hn s i
    split_ifs at h₁ <;> omega

abbrev Tests (n r : ℕ) := Fin n ⊕ Class r × Bool

private def limit (d : ℕ) (i : Fin n) (c : Class r) :=
  Fintype.card {p : Packet n r d // packetClass hn i p = c}

private def sides (d : ℕ) (i : Fin n) (side : Bool) :
    Tests n r → Form (Class r × A.I)
  | .inl j =>
    if side then ⟨fun z => A.cross z.2 j, if i ≤ j then 1 else 0⟩
    else ⟨fun z => A.cross z.2 i, 0⟩
  | .inr (c, t) =>
    if t = side then ⟨fun z => if z.1 = c then 1 else 0, side.toNat⟩
    else ⟨fun _ => 0, limit hn d i c + side.toNat⟩

private theorem class_total (x : A.CountBit r d → Bool) (c : Class r) :
    linear (fun z => if z.1 = c then 1 else 0) x = ∑ j, A.cnt x (c, j) := by
  unfold linear
  rw [Fintype.sum_prod_type, sum_comm]
  simp only [mul_ite, mul_one, mul_zero, sum_ite_eq', mem_univ, ite_true, cnt]

private theorem guard_tests (i : Fin n) (x : A.CountBit r d → Bool) :
    A.guard hn i x ↔ ∀ u : Tests n r,
      (A.sides hn d i false u).value x < (A.sides hn d i true u).value x := by
  let s (i : Fin n) := ∑ z, A.cnt x z * A.cross z.2 i
  let t (c : Class r) := ∑ z, A.cnt x (c, z)
  let test (u : Tests n r) := (A.sides hn d i false u).value x < (A.sides hn d i true u).value x
  have h₀ : linear (fun _ => 0) x = 0 := by simp [linear]
  have h₁ (j : Fin n) : test (.inl j) ↔ s i < s j + if i ≤ j then 1 else 0 := Iff.rfl
  have h₂ (c : Class r) : test (.inr (c, false)) ↔ t c ≤ limit hn d i c := by
    simp [test, sides, Form.value, class_total, h₀, t]
  have h₃ (c : Class r) : test (.inr (c, true)) ↔ limit hn d i c ≤ t c := by
    simp [test, sides, Form.value, class_total, h₀, t]
  change (∀ c, t c = limit hn d i c) ∧ i = first hn s ↔ ∀ u, test u
  rw [first_iff]
  constructor
  · rintro ⟨ht, hs⟩ (j|⟨c, _|_⟩)
    · exact (h₁ j).2 (hs j)
    · exact (h₂ c).2 (ht c).le
    · exact (h₃ c).2 (ht c).ge
  · intro h
    exact ⟨fun c => le_antisymm ((h₂ c).mp (h _)) ((h₃ c).mp (h _)), fun j => (h₁ j).mp (h _)⟩

abbrev registerWidth (n r d : ℕ) := Nat.clog 2 (Fintype.card (Packet n r d) + 1)

private theorem sides_lt {M : ℕ} (hM : 1 ≤ M) (hc : ∀ s j, A.cross s j ≤ M)
    (hv : Fintype.card (Class r × A.I) * (2 ^ registerWidth n r d * M) +
      Fintype.card (Packet n r d) + 1 < 2 ^ v)
    (i : Fin n) (b : Bool) (u : Tests n r) (x : A.CountBit r d → Bool) :
    (A.sides hn d i b u).value x < 2 ^ v := by
  have hh : ∀ j, (A.sides hn d i b u).factors j ≤ M := by
    intro j
    rcases u with k|⟨t, y⟩
    · cases b <;> exact hc _ _
    · by_cases hy : y = b <;> by_cases ht : j.1 = t <;> simp [sides, hy, ht, hM]
  have ho : (A.sides hn d i b u).offset ≤ Fintype.card (Packet n r d) + 1 := by
    rcases u with k|⟨t, y⟩
    · cases b <;> by_cases hi : i ≤ k <;> simp [sides, hi]
    · have : limit hn d i t ≤ Fintype.card (Packet n r d) := Fintype.card_subtype_le _
      have : b.toNat ≤ 1 := by cases b <;> decide
      by_cases hy : y = b <;> simp only [sides, hy, ite_true, ite_false] <;> omega
  exact lt_of_le_of_lt (Nat.add_le_add (linear_le hh x) ho) (by rw [add_assoc] at hv; exact hv)

def guardCost (r d v : ℕ) :=
  100000 * (1 + Fintype.card (Tests n r)) *
    (1 + Fintype.card (Class r × A.I) * registerWidth n r d) * (1 + v)

theorem guard_net {M : ℕ} (hM : 1 ≤ M) (hc : ∀ s j, A.cross s j ≤ M)
    (hv : Fintype.card (Class r × A.I) * (2 ^ registerWidth n r d * M) +
      Fintype.card (Packet n r d) + 1 < 2 ^ v) (i : Fin n) :
    Install.Weight F (fun x : A.CountBit r d → Bool => if A.guard hn i x then 1 else 0)
      (A.guardCost r d v) := by
  simp only [guard_tests]
  exact checks_net F (A.sides hn d i false) (A.sides hn d i true) v _
    (A.sides_lt hn hM hc hv i false) (A.sides_lt hn hM hc hv i true)

end Unification.OmegaNetworks.Diagonal.Expansion
end

section
/-! # Register and circuit size bounds for the report checks -/

namespace Unification.OmegaNetworks.Diagonal.Expansion
open Classical
variable {F : Type} [Field F] {n r d h : ℕ} (A : Expansion F n h)

private theorem class_card (r : ℕ) : Fintype.card (Class r) = r ^ 3 := by simp [Class]; ring

theorem guard_size (hn : 2 ≤ n) (w : ℕ)
    (hw : 100000000 ≤ w) (hnw : n ≤ w) (hI : Fintype.card A.I ≤ w)
    (hc : ∀ s i, A.cross s i ≤ w) (hr : 0 < r) (hrw : r ^ 6 ≤ 2 ^ w)
    (hpc : Fintype.card (Packet n r d) < (2 ^ w) ^ 8) (i : Fin n) :
    Install.Weight F (fun x : A.CountBit r d → Bool => if A.guard hn i x then 1 else 0)
      (2 ^ w * w ^ 5) := by
  let N := 2 ^ w
  have hwN : w < N := Nat.lt_two_pow_self
  have hN : 2 ≤ N := by omega
  have hw' : 1 ≤ w := by omega
  have hword : registerWidth n r d ≤ w * 8 := by
    apply Nat.clog_le_of_le_pow
    rwa [pow_mul]
  have hr' : 1 ≤ r ^ 3 := Nat.one_le_pow _ _ hr
  have hrN : r ^ 3 ≤ N := (Nat.pow_le_pow_right hr (by decide : 3 ≤ 6)).trans hrw
  have hrows : Fintype.card (Class r × A.I) ≤ r ^ 3 * w := by
    rw [Fintype.card_prod, class_card]
    gcongr
  have htests : Fintype.card (Tests n r) ≤ n + 2 * r ^ 3 := by
    simp only [Tests, Fintype.card_sum, Fintype.card_fin, Fintype.card_prod, Fintype.card_bool]
    exact le_of_eq (by ring)
  have hupper : Fintype.card (Class r × A.I) * (2 ^ registerWidth n r d * w) +
      Fintype.card (Packet n r d) + 1 < 2 ^ (w * 13) := by
    calc
      _ ≤ (r ^ 3 * w) * (2 ^ (w * 8) * w) + N ^ 8 := by
        rw [add_assoc]
        exact Nat.add_le_add (Nat.mul_le_mul hrows (by gcongr)) hpc
      _ ≤ (N * N) * (N ^ 8 * N) + N ^ 8 := by rw [pow_mul]; gcongr
      _ = N ^ 11 + N ^ 8 := by ring
      _ ≤ 2 * N ^ 11 := by rw [two_mul]; gcongr; omega
      _ < N ^ 2 * N ^ 11 := by gcongr; nlinarith
      _ = 2 ^ (w * 13) := by unfold N; rw [← pow_add, pow_mul]
  apply (A.guard_net hn hw' hc hupper i).mono
  unfold guardCost
  have h₁ : 1 + Fintype.card (Tests n r) ≤ 4 * r ^ 3 * w := by
    nlinarith only [htests, hnw, hr', hw', Nat.le_mul_of_pos_left w hr',
      Nat.le_mul_of_pos_right (r ^ 3) hw']
  have h₂ : 1 + Fintype.card (Class r × A.I) * registerWidth n r d ≤ 9 * r ^ 3 * w ^ 2 := by
    have ht := Nat.mul_le_mul hrows hword
    have : 0 < r ^ 3 * w ^ 2 := by positivity
    nlinarith only [ht, this]
  calc
    _ ≤ 100000 * (4 * r ^ 3 * w) * (9 * r ^ 3 * w ^ 2) * (14 * w) := by gcongr; omega
    _ = r ^ 6 * 50400000 * w ^ 4 := by ring
    _ ≤ 2 ^ w * w * w ^ 4 := by gcongr; omega
    _ = _ := by ring

end Unification.OmegaNetworks.Diagonal.Expansion
end

section
/-!
# A bank fixed before the diagram is known

Use one template per cube coordinate. A small power of the processor
length covers every polylogarithmic factor in the individual scripts.
The same scripts can be reused in many copies.
-/

namespace Unification.OmegaNetworks.Processor
open Filter

theorem poly_bound (q k : ℕ) (hk : 0 < k) :
    ∀ᶠ w : ℕ in atTop, w ^ q ≤ 2 ^ (w / k) := by
  have ht : Tendsto (fun w : ℕ => (w : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hp := isLittleO_pow_exp_pos_mul_atTop q (by positivity : 0 < Real.log 2 / (2 * k))
  filter_upwards [eventually_ge_atTop k, ht.eventually hp.eventuallyLE] with w hw he
  have hw' : w ≤ (2 * k) * (w / k) := by
    have := Nat.mod_add_div w k
    have := Nat.mod_lt w hk
    have := Nat.le_mul_of_pos_right k (Nat.div_pos hw hk)
    rw [mul_assoc]
    omega
  have hj : (w : ℝ) / (2 * k) ≤ (w / k : ℕ) := by
    rw [div_le_iff₀ (by positivity), mul_comm]
    exact_mod_cast hw'
  have h : (w : ℝ) ^ q ≤ (2 : ℝ) ^ (w / k) := by
    calc
      _ ≤ Real.exp (Real.log 2 / (2 * k) * w) := by
        simpa only [Real.norm_of_nonneg (by positivity : 0 ≤ (w : ℝ) ^ q),
          Real.norm_of_nonneg (Real.exp_nonneg _)] using he
      _ = (2 : ℝ) ^ ((w : ℝ) / (2 * k)) := by rw [Real.rpow_def_of_pos (by positivity)]; congr 1; ring
      _ ≤ _ := by rw [← Real.rpow_natCast]; exact Real.rpow_le_rpow_of_exponent_le (by norm_num) hj
  exact_mod_cast h

private theorem log_rate (C K q w : ℕ) (hw : 2 ≤ w) (hc : C * (2 + K * 2 ^ q) ≤ w) :
    C * (2 + K * (1 + Nat.clog 2 (2 ^ w + 3)) ^ q) ≤ w ^ (q + 1) := by
  have hg : Nat.clog 2 (2 ^ w + 3) ≤ w + 1 := by
    apply Nat.clog_le_of_le_pow
    have h : 2 ^ 2 ≤ 2 ^ w := Nat.pow_le_pow_right (by decide : 0 < 2) hw
    rw [pow_succ]
    omega
  calc
    _ ≤ C * (2 * w ^ q + K * (2 * w) ^ q) := by
      gcongr
      · exact Nat.le_mul_of_pos_right _ (by positivity)
      · omega
    _ = C * (2 + K * 2 ^ q) * w ^ q := by rw [mul_pow]; ring
    _ ≤ w * w ^ q := Nat.mul_le_mul_right _ hc
    _ = _ := (pow_succ' _ _).symm

private theorem card_bits (F : Type) [Fintype F] {n : ℕ} (b : Bank (Fin n)) :
    Fintype.card (b.Bits F) =
      ∑ i, 2 ^ (b.width i + 1) * (4 * (b.width i + 1) + 16 * Fintype.card F) := by
  simp only [Bank.Bits, Fintype.card_sigma]
  exact Finset.sum_congr rfl (fun i _ => card_script F (b.width i + 1))

theorem scales (F : Type) [Field F] [Fintype F] (n C K q : ℕ) (hn : 2 ≤ n) :
    ∀ᶠ w : ℕ in atTop,
      let N := 2 ^ w
      let r := 2 ^ (w / (16 * n))
      let d := 2 ^ (w / (32 * n))
      ∃ b : Bank (Fin n), b.budget F ≤ N * w ^ (q + 8) ∧
        Fintype.card (b.Bits F) ≤ N / 2048 / 2 ∧
        ∀ i : Fin n, C * N * d * (2 + K * (1 + Nat.clog 2 (N + 3)) ^ q) ≤ 2 ^ (b.width i) * r ∧
          4 * r ≤ d * 2 ^ (b.repetitions i) := by
  let T := 2 + C * (2 + K * 2 ^ q) + 64 * n * templateCost F + 8192 * n * (8 + 16 * Fintype.card F)
  filter_upwards [eventually_ge_atTop T, poly_bound (q + 4) (32 * n) (by omega)] with w hT he
  intro N r d
  have hw : 2 ≤ w := by omega
  let j := w / (32 * n)
  have hj : j ≤ w := Nat.div_le_self _ _
  have hr : w / (16 * n) / 2 = j := by
    rw [Nat.div_div_eq_div_mul, show 16 * n * 2 = 32 * n by ring]
  have hr₀ : d * d ≤ r := by
    change 2 ^ j * 2 ^ j ≤ 2 ^ (w / (16 * n))
    rw [← pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have hr₁ : r ≤ d * d * 2 := by
    change 2 ^ (w / (16 * n)) ≤ 2 ^ j * 2 ^ j * 2
    rw [← pow_add, ← pow_succ]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  let L := Nat.log 2 (w ^ (q + 1)) + 1
  have hlo : w ^ (q + 1) ≤ 2 ^ L := (Nat.lt_pow_succ_log_self (by decide) _).le
  have hhi : 2 ^ L ≤ w ^ (q + 2) := by
    dsimp only [L]
    rw [pow_succ, show q + 2 = (q + 1) + 1 by omega, pow_succ w (q + 1)]
    exact Nat.mul_le_mul (Nat.pow_log_le_self 2 (by positivity)) hw
  have hL : L ≤ j := by
    have h := hhi.trans ((Nat.pow_le_pow_right (by omega : 0 < w) (by omega : q + 2 ≤ q + 4)).trans he)
    exact (pow_le_pow_iff_right₀ (by decide : 1 < (2 : ℕ))).mp h
  let u := w - j + L
  have hu : u ≤ w := by omega
  have hd : 2 ^ (w - j) * d = N := by change 2 ^ (w - j) * 2 ^ j = 2 ^ w; rw [← pow_add, Nat.sub_add_cancel hj]
  have hu' : 2 ^ u = 2 ^ (w - j) * 2 ^ L := pow_add _ _ _
  have hd' : 2 ^ (j + 3) = 8 * d := by rw [pow_add, mul_comm]; rfl
  let b : Bank (Fin n) := ⟨fun _ => u, fun _ => j + 3⟩
  refine ⟨b, ?_, ?_, fun i => ⟨?_, ?_⟩⟩
  · simp only [Bank.budget, b, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, Nat.cast_id, hd', hu']
    calc
      _ = n * templateCost F * 8 * N * 2 ^ L * (u + 2) ^ 3 := by rw [← hd]; ring
      _ ≤ n * templateCost F * 8 * N * w ^ (q + 2) * (2 * w) ^ 3 := by gcongr; omega
      _ = N * (64 * n * templateCost F) * w ^ (q + 5) := by rw [show q + 5 = (q + 2) + 3 by omega, pow_add w (q + 2)]; ring
      _ ≤ N * w * w ^ (q + 5) := by gcongr; omega
      _ ≤ _ := by
        rw [mul_assoc, ← pow_succ']
        exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (by omega))
  · apply (Nat.le_div_iff_mul_le (by decide)).mpr
    apply (Nat.le_div_iff_mul_le (by decide)).mpr
    rw [card_bits]
    simp only [b, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_id]
    have ht : 4 * (u + 1) + 16 * Fintype.card F ≤ (8 + 16 * Fintype.card F) * w := by
      have := Nat.le_mul_of_pos_right (Fintype.card F) (by omega : 0 < w)
      nlinarith
    calc
      _ ≤ n * (2 ^ (u + 1) * ((8 + 16 * Fintype.card F) * w)) * 2 * 2048 := by gcongr
      _ = 2 ^ (w - j) * (8192 * n * (8 + 16 * Fintype.card F) * 2 ^ L * w) := by rw [pow_succ, hu']; ring
      _ ≤ 2 ^ (w - j) * (w * w ^ (q + 2) * w) := by gcongr; omega
      _ = 2 ^ (w - j) * w ^ (q + 4) := by rw [← pow_succ', ← pow_succ]
      _ ≤ N := by rw [← hd]; exact Nat.mul_le_mul_left _ he
  · have h := (log_rate C K q w hw (by omega)).trans hlo
    calc
      _ = N * d * (C * (2 + K * (1 + Nat.clog 2 (N + 3)) ^ q)) := by ring
      _ ≤ N * d * 2 ^ L := Nat.mul_le_mul_left _ h
      _ = 2 ^ u * (d * d) := by rw [hu', ← hd]; ring
      _ ≤ _ := Nat.mul_le_mul_left _ hr₀
  · change 4 * r ≤ d * 2 ^ (j + 3)
    rw [hd']
    nlinarith only [hr₁]

end Unification.OmegaNetworks.Processor
end

/-!
# Which broadcast strings can contribute

An ordinary branch requires a feasible report. An infeasible count
table has an empty symbol space, hence zero weight at every site.
The extra branch uses the all-zero broadcast.
-/

noncomputable section
namespace Unification.OmegaNetworks.Diagonal.Expansion

variable {F : Type} [Field F] {n h : ℕ} (A : Expansion F n h) (hn : 2 ≤ n)
  (N r d b : ℕ) (hb : Nat.clog 2 n + r ^ 3 * Fintype.card A.I *
    Nat.clog 2 (Fintype.card (Packet n r d) + 1) + 1 ≤ b)

def stamp (i : Fin n) (z : Fin b → Bool) : Prop :=
  z (A.reportPort r d b hb (.inl ())) = true ∧
    (∀ j, z (A.reportPort r d b hb (.inr (.inl j))) = i.val.testBit j.val) ∧
    ∀ k ∉ Set.range (A.reportPort r d b hb), z k = false

def readCounts (z : Fin b → Bool) (p : A.CountBit r d) : Bool :=
  z (A.reportPort r d b hb (.inr (.inr p)))

@[simp] theorem readCounts_encodeReport (R : A.Accepted (r := r) (d := d) hn (A.budget hn N)) :
    A.readCounts r d b hb (A.encodeReport hn N r d b hb (some R)) = A.countBits R.val :=
  funext (A.encodeReport_count hn N r d b hb R)

theorem guard_broadcast (hbudget : ∀ s : Packet n r d → A.I, A.budget hn N (A.report hn s))
    (i : Fin n) (z : Fin b → Bool) :
    A.stamp r d b hb i z ∧ A.guard hn i (A.readCounts r d b hb z) ↔
      ∃ R : A.Accepted (r := r) (d := d) hn (A.budget hn N),
        A.feasible hn R.val ∧ R.val.1 = i ∧ A.encodeReport hn N r d b hb (some R) = z := by
  rw [A.guard_iff hn N hbudget]
  constructor
  · rintro ⟨⟨hflag, hcut, hpad⟩, R, hf, hi, hcount⟩
    refine ⟨R, hf, hi, funext fun j => ?_⟩
    by_cases hj : j ∈ Set.range (A.reportPort r d b hb)
    · obtain ⟨_|k|p, rfl⟩ := hj
      · exact (A.encodeReport_flag hn N r d b hb R).trans hflag.symm
      · rw [encodeReport_cut, hi, hcut]
      · rw [encodeReport_count, hcount]
        rfl
    · exact (A.encodeReport_pad hn N r d b hb (some R) j hj).trans (hpad j hj).symm
  · rintro ⟨R, hf, rfl, rfl⟩
    exact ⟨⟨A.encodeReport_flag hn N r d b hb R, A.encodeReport_cut hn N r d b hb R,
      A.encodeReport_pad hn N r d b hb (some R)⟩, R, hf, rfl,
      (A.readCounts_encodeReport hn N r d b hb R).symm⟩

end Unification.OmegaNetworks.Diagonal.Expansion

namespace Unification.OmegaNetworks.Processor.Controller

open Diagonal
variable {F : Type} [Field F] [Fintype F] {N l d B n r h : ℕ}
  {P : Format N l d n r h} {A : Expansion F n h} {hn : 2 ≤ n} {M : Bank (Fin n)}
  (C : Controller P A hn M B) (i : Fin (3 * r)) (c : M.Bits F → Bool)

theorem site_infeasible (R : P.Reports A hn B) (y : Fin (N / 4) → Bool)
    (hf : ¬ A.feasible hn R.val) : C.site i c R y = 0 := by
  classical
  have he := mt (A.feasible_symbols hn R.val N (T := Pin N l l r)).mpr hf
  unfold site Expansion.extraProcessor
  rw [Encoded.worker_eq]
  simp only [Encoded.localize, he, dite_false, ite_self, Finset.sum_const_zero]

theorem run_invalid (z : Fin l → Bool) (y : Fin (N / 4) → Bool) (hz : z ≠ fun _ => false)
    (hr : ∀ R : P.Reports A hn B, A.feasible hn R.val →
      A.encodeReport hn N r (B * P.count) l C.fits (some R) ≠ z) :
    C.run i c z y = 0 := by
  classical
  let e := A.encodeReport hn N r (B * P.count) l C.fits
  by_cases h : z ∈ Set.range e
  · obtain ⟨_|R, rfl⟩ := h
    · exact (hz (funext (A.encodeReport_none hn N r (B * P.count) l C.fits))).elim
    · unfold run Machine.branch
      rw [e.injective.extend_apply]
      exact C.site_infeasible i c R y (fun hf => hr R hf rfl)
  · unfold run Machine.branch
    exact Function.extend_apply' _ _ _ h

end Unification.OmegaNetworks.Processor.Controller
end

/-!
# Dispatching the processor by its broadcast header

One control bit and the cut select a fixed-cut implementation. The
remaining checks impose the class counts and pin the unused bits.
A separate all-zero case realizes the unit branch.
-/

noncomputable section
namespace Unification.OmegaNetworks.Processor.Controller

open Diagonal Classical Install
variable {F : Type} [Field F]

private theorem pin_net {I J : Type} [Fintype I] [Fintype J] (a : J → I) :
    Weight F (fun x => if ∀ j, x (a j) = false then 1 else 0)
      (Fintype.card I + 4 * Fintype.card J + 17) := by
  have h := ((BNet.any F J).pull a).weight
    (Weight.dense F Unit (fun x => if x () then 0 else 1))
  convert h using 1
  · funext x
    simp only [Function.comp_apply, decide_eq_true_eq, ← Bool.not_eq_true, ← not_exists, ite_not]
  · simp; omega

variable [Fintype F] {N l d B n r h g m : ℕ}
  {P : Format N l d n r h} {A : Expansion F n h} {hn : 2 ≤ n} {M : Bank (Fin n)}
  (C : Controller P A hn M B)

private abbrev Input (N l : ℕ) := Machine.Ports N l l → Bool
private abbrev Header (n : ℕ) := Unit ⊕ Fin (Nat.clog 2 n)
private abbrev port := A.reportPort r (B * P.count) l C.fits
private abbrev reportCode := A.encodeReport hn N r (B * P.count) l C.fits

/-- Correctness on the literals and reports used by the diagonal contraction. -/
def Handles (k : Fin n) (f : (Machine.Ports N l l → Bool) → F) : Prop :=
  ∀ i c (R : P.Reports A hn B) y, R.val.1 = k → A.feasible hn R.val →
    f (Sum.elim (C.code (some (i, c))) (Sum.elim (C.reportCode (some R)) y)) = C.site i c R y

private def head : Header n → Fin l
  | .inl _ => C.port (.inl ())
  | .inr j => C.port (.inr (.inl j))

private def parse (x : Header n → Bool) : Option (Fin n) :=
  if h : x (.inl ()) = true ∧ Processor.number (x ∘ Sum.inr) < n then
    some ⟨Processor.number (x ∘ Sum.inr), h.2⟩ else none

private theorem parse_report (R : P.Reports A hn B) :
    parse (C.reportCode (some R) ∘ C.head) = some R.val.1 := by
  have ht : Processor.number ((C.reportCode (some R) ∘ C.head) ∘ Sum.inr) = R.val.1.val := by
    simp only [Function.comp_def, head, reportCode, port, Expansion.encodeReport_cut]
    exact number_test _ (R.val.1.isLt.trans_le (Nat.le_pow_clog (by decide) _))
  unfold parse
  simp only [ht, Function.comp_apply, head, port, reportCode, Expansion.encodeReport_flag,
    R.val.1.isLt, and_self, dite_eq_left]

private abbrev Pad := {i : Fin l // i ∉ Set.range C.port}

private def good (k : Fin n) (z : Fin l → Bool) : Prop :=
  (∀ j : C.Pad, z j.val = false) ∧ A.guard hn k (A.readCounts r (B * P.count) l C.fits z)

private theorem good_iff (z : Fin l → Bool) (k : Fin n) (hk : parse (z ∘ C.head) = some k) :
    C.good k z ↔ ∃ R : P.Reports A hn B,
      A.feasible hn R.val ∧ R.val.1 = k ∧ C.reportCode (some R) = z := by
  rw [← A.guard_broadcast hn N r (B * P.count) l C.fits C.packets k z]
  unfold good
  apply and_congr_left'
  unfold parse at hk
  split at hk
  · rename_i h
    have he : Processor.number ((z ∘ C.head) ∘ Sum.inr) = k.val := congrArg Fin.val (Option.some.inj hk)
    have ht (j : Fin (Nat.clog 2 n)) : z (C.port (.inr (.inl j))) = k.val.testBit j.val := by
      rw [← he, test_number]
      rfl
    exact ⟨fun hb => ⟨h.1, ht, fun j hj => hb ⟨j, hj⟩⟩, fun hb j => hb.2.2 j.val j.property⟩
  · contradiction

private def broadcast (x : Input N l) : Fin l → Bool := fun j => x (.inr (.inl j))

private def step (f : Fin n → Input N l → F) : Option (Fin n) → Input N l → F
  | none, x => if ∀ j, x (.inr j) = false then 1 else 0
  | some k, x => if C.good k (broadcast x) then f k x else 0

private def runAt (f : Fin n → Input N l → F) (x : Input N l) : F :=
  C.step f (parse (broadcast x ∘ C.head)) x

private theorem runAt_zero (f : Fin n → Input N l → F) (ξ : Fin l → Bool) (y : Fin (N / 4) → Bool) :
    C.runAt f (Sum.elim ξ (Sum.elim (fun _ => false) y)) =
      if y = (fun _ => false) then 1 else 0 := by
  simp [runAt, broadcast, parse, step, funext_iff]

private theorem runAt_eq (f : Fin n → Input N l → F) (hf : ∀ k, C.Handles k (f k))
    (i : Fin (3 * r)) (c : M.Bits F → Bool) (z : Fin l → Bool) (y : Fin (N / 4) → Bool) :
    C.runAt f (Sum.elim (C.code (some (i, c))) (Sum.elim z y)) = C.run i c z y := by
  by_cases hz : z = fun _ => false
  · have he : C.reportCode none = z := (funext (A.encodeReport_none hn N r _ l C.fits)).trans hz.symm
    rw [hz, runAt_zero, ← hz, ← he, run, Machine.branch, C.reportCode.injective.extend_apply]
    rfl
  change C.step f (parse (z ∘ C.head)) _ = _
  by_cases hvalid : ∃ R : P.Reports A hn B, A.feasible hn R.val ∧ C.reportCode (some R) = z
  · obtain ⟨R, hR, rfl⟩ := hvalid
    have hp := C.parse_report R
    have hg := (C.good_iff _ _ hp).mpr ⟨R, hR, rfl, rfl⟩
    rw [hp, run, Machine.branch, C.reportCode.injective.extend_apply]
    change (if C.good R.val.1 (C.reportCode (some R)) then _ else _) = C.site i c R y
    rw [ite_eq_left hg]
    exact hf _ i c R y rfl hR
  · rw [C.run_invalid i c z y hz (fun R h he => hvalid ⟨R, h, he⟩)]
    cases hp : parse (z ∘ C.head) with
    | none =>
      unfold step
      exact ite_eq_right (fun h => hz (funext (fun j => h (.inl j))))
    | some k =>
      have hh : ¬ C.good k z := by
        rintro h
        obtain ⟨R, hR, _, he⟩ := (C.good_iff z k hp).mp h
        exact hvalid ⟨R, hR, he⟩
      exact ite_eq_right hh

private theorem step_net (f : Fin n → Input N l → F)
    (hg : ∀ k, Weight F (fun x : A.CountBit r (B * P.count) → Bool => if A.guard hn k x then 1 else 0) g)
    (hf : ∀ k, Weight F (f k) m) (s : Option (Fin n)) :
    Weight F (C.step f s) (g + m + 50 * (l + l + N / 4 + 1)) := by
  let I := Machine.Ports N l l
  have hI : Fintype.card I = l + l + N / 4 := by simp [I, Machine.Ports, Nat.add_assoc]
  cases s with
  | none =>
    have h := pin_net (F := F) (Sum.inr : Fin l ⊕ Fin (N / 4) → I)
    apply h.mono
    rw [hI, Fintype.card_sum, Fintype.card_fin, Fintype.card_fin]
    omega
  | some k =>
    let pads : C.Pad → I := fun j => .inr (.inl j.val)
    let counts : A.CountBit r (B * P.count) → I := fun j => .inr (.inl (C.port (.inr (.inr j))))
    have hp : Fintype.card C.Pad ≤ l := by
      exact (Fintype.card_subtype_le _).trans_eq (Fintype.card_fin l)
    have hc : Fintype.card (A.CountBit r (B * P.count)) ≤ Fintype.card I := by
      apply Fintype.card_le_of_injective counts
      intro i j he
      exact Sum.inr.inj (Sum.inr.inj (C.port.injective (Sum.inl.inj (Sum.inr.inj he))))
    have hw := (pin_net (F := F) pads).mul (((hg k).pull counts).mul (hf k))
    convert hw.mono (n := g + m + 50 * (l + l + N / 4 + 1)) (by rw [hI] at hc ⊢; omega) using 1
    funext x
    simp only [step, good, ite_mul, one_mul, zero_mul, broadcast, pads]
    by_cases hpad : ∀ j : C.Pad, x (.inr (.inl j.val)) = false
    · simp only [hpad, implies_true, true_and, ite_true]; rfl
    · simp only [hpad, false_and, ite_false]

def dispatchCost (n : ℕ) := 100 * (1 + Weight.switchCost (1 + Nat.clog 2 n))

/-- Only the fixed-cut site computations and the count guard need their
own cost estimates. The other control and pin tests are linear. -/
theorem dispatch
    (hg : ∀ k, Weight F (fun x : A.CountBit r (B * P.count) → Bool => if A.guard hn k x then 1 else 0) g)
    (hf : ∀ k, ∃ f, Weight F f m ∧ C.Handles k f) :
    ∃ U v, C.Agrees U ∧ Net F (Machine.tape N l l) .unit U v ∧
      v ≤ dispatchCost n * (g + m + (l + l + N / 4) + 1) := by
  choose f hm hsite using hf
  let I := Machine.Ports N l l
  let addr : Header n ⊕ I → I := Sum.elim (fun i => .inr (.inl (C.head i))) id
  have hs := Weight.switch (fun s => C.step f (parse s)) (fun s => C.step_net f hg hm (parse s))
  have hrun : Weight F (C.runAt f) (dispatchCost n * (g + m + (l + l + N / 4) + 1)) := by
    apply (hs.pull addr).mono
    have hi : Fintype.card I = l + l + N / 4 := by simp [I, Machine.Ports, Nat.add_assoc]
    have hh : 1 + Nat.clog 2 n ≤ l := by have := C.fits; omega
    simp only [Header, Fintype.card_sum, Fintype.card_unit, Fintype.card_fin]
    unfold dispatchCost
    ring_nf
    omega
  obtain ⟨v, hv, net⟩ := hrun (Machine.tape N l l) (Machine.address N l l).symm
  refine ⟨_, v, ?_, net, hv⟩
  have he (ξ z : Fin l → Bool) (y : Fin (N / 4) → Bool) :
      bits (Machine.tape N l l) (Machine.feed ξ z y) ∘ (Machine.address N l l).symm =
        Sum.elim ξ (Sum.elim z y) := by
    funext j
    rw [Function.comp_apply, Machine.bits_feed, Equiv.apply_symm_apply]
  constructor
  · simp only [pad, he, runAt_zero, ite_true]
  · intro i c z y
    simpa only [he] using C.runAt_eq f hsite i c z y

end Unification.OmegaNetworks.Processor.Controller
end

section
/-!
# Separating the controller estimate from the network being simulated

After fixing the input length the controller has no diagram, network
or vertex tables as parameters. This file reduces implementation of
the diagonal processor to a size estimate for that controller.
-/

namespace Unification.OmegaNetworks.Processor
open Diagonal Machine Filter

variable {F : Type} [Field F] [Fintype F]

/-- The controller carries out the report and wiring operations around
a fixed-size bank of template interpreters. -/
def ControlBound (F : Type) [Field F] [Fintype F] : Prop :=
  ∀ n h C Q : ℕ, ∀ hn : 2 ≤ n, 0 < h → 4 ≤ C → ∀ A : Expansion F n h,
    ∃ k : ℕ, ∀ᶠ w : ℕ in atTop,
      let N := 2 ^ w
      let r := 2 ^ (w / (16 * n))
      let d := 2 ^ (w / (32 * n))
      let l := N / 2048
      let B := (3 * r + d - 1) / d
      ∀ fa : Machine.Ports N l l → Label n r,
        (∀ z, multiplicity fa z * r ^ n ≤ 4 * N) →
        (∀ i g, multiplicity (fun t : Fin l => fa (.inl t) i) g * r ≤ 2 * l) →
        let P := Format.prescribed d h (rounds n r h (12 * (C * N * d))) fa
        ∀ M : Bank (Fin n), M.budget F ≤ N * w ^ Q → r ^ n ≤ C * N * d →
          (∀ i, 100 * C * N * d ≤ 2 ^ M.width i * r) →
          Nonempty (Controller P A hn M B) →
          ∃ (S : Controller P A hn M B) (U : Val (tape N l l) → Val .unit → F) (v : ℕ),
            S.Agrees U ∧ Net F (tape N l l) .unit U v ∧ v ≤ N * w ^ k

theorem programmable_of_control (hctrl : ControlBound F) (K q : ℕ) :
    Programmable F (Cheap F K q) := by
  intro C hC n h hn hh A
  obtain ⟨k, hk⟩ := hctrl n h C (q + 8) hn hh hC A
  obtain ⟨δ, _, hs⟩ := Diagonal.scales C n h (Fintype.card A.I) hC hn
  refine ⟨k, ?_⟩
  filter_upwards [hk, hs, scales F n (1000000 * C) K q hn, eventually_ge_atTop (64 * n)] with w ctrl sc hb hw
  let N := 2 ^ w
  let r := 2 ^ (w / (16 * n))
  let d := 2 ^ (w / (32 * n))
  let l := N / 2048
  let B := (3 * r + d - 1) / d
  have ⟨hd, hd', _⟩ := batch_floor w n
  have s : Diagonal.Scales C n h (Fintype.card A.I) N r l l d 0 B :=
    sc.2 d 0 hd hd' (by simp)
  have hr : 16 ≤ r := by
    have ht : 4 ≤ w / (16 * n) := (Nat.le_div_iff_mul_le (by omega)).mpr (by omega)
    exact Nat.pow_le_pow_right (n := 2) (by decide) ht
  obtain ⟨M, hm, hbit, hspec⟩ := hb
  have hl : 1 + 3 * r + Fintype.card (M.Bits F) ≤ l := by
    have hsq : r ^ 2 ≤ l := (Nat.pow_le_pow_right (by omega) hn).trans s.labels
    have hlin : 2 * (1 + 3 * r) ≤ l := by nlinarith
    change Fintype.card (M.Bits F) ≤ l / 2 at hbit
    omega
  have hsize : r ^ n ≤ C * N * d :=
    s.labels.trans ((by omega : l ≤ N).trans
      ((Nat.le_mul_of_pos_left N (by omega : 0 < C)).trans (Nat.le_mul_of_pos_right _ hd)))
  have hwidth : ∀ i, 1000000 * C * N * d * rate K q (N + 2) ≤ 2 ^ M.width i * r := by
    intro i
    rw [rate, show 1 + (N + 2) = N + 3 by omega]
    exact (hspec i).1
  have hrepeat (i : Fin n) : B ≤ 2 ^ M.repetitions i :=
    (Nat.mul_le_mul_right_iff hd).mp (s.copies.trans (by rw [mul_comm _ d]; exact (hspec i).2))
  intro fa hf hf'
  let P := Format.prescribed d h (rounds n r h (12 * (C * N * d))) fa
  by_cases hex : Nonempty (Controller P A hn M B)
  · have hroom (i : Fin n) : 100 * C * N * d ≤ 2 ^ M.width i * r := by
      calc
        _ ≤ 1000000 * C * N * d := by gcongr; decide
        _ ≤ 1000000 * C * N * d * rate K q (N + 2) := Nat.le_mul_of_pos_right _ (by unfold rate; omega)
        _ ≤ _ := hwidth i
    obtain ⟨S, U, v, hu, hnet, hv⟩ := ctrl fa hf hf' M hm hsize hroom hex
    refine ⟨U, S.pad, v, hu.1, hnet, hv, ?_⟩
    intro _ D hD G _ had T hcol ht hc hcode
    exact S.programs T (Format.ofScheme_eq T hcol ht) had
      (bill_bound T M hc hD s.pos hsize hwidth) hrepeat hcode U hu
  · obtain ⟨v, hv, hnet⟩ := DNet.discard F (tape N l l)
    let pad := (bits (tape N l l)).symm (fun _ => false)
    refine ⟨fun _ _ => 1, pad, v, rfl, hnet, ?_, ?_⟩
    · rw [wd_word] at hv
      exact (hv.trans s.tape).trans (Nat.le_mul_of_pos_right _ (pow_pos (by omega : 0 < w) _))
    · intro _ D hD G _ _ T hcol ht hc hcode
      have he := controller_exists T M hcode hl (bill_bound T M hc hD s.pos hsize hwidth)
      rw [Format.ofScheme_eq T hcol ht] at he
      exact (hex he).elim

end Unification.OmegaNetworks.Processor
end

section
/-!
# Bounding the overhead of dispatch at the diagonal scale

Only feasible broadcasts at one fixed cut have to be supplied by
the site implementation. The dispatcher checks all public conditions
and handles malformed broadcasts and the separate unit branch.
-/

namespace Unification.OmegaNetworks.Processor

open Diagonal Filter
variable {F : Type} [Field F] [Fintype F] {n h : ℕ}

private theorem packet_count (w n C h : ℕ) (hn : 2 ≤ n) (hw : 12 * C + 8 ≤ w) :
    let N := 2 ^ w
    let r := 2 ^ (w / (16 * n))
    let d := 2 ^ (w / (32 * n))
    let B := (3 * r + d - 1) / d
    r ^ 6 ≤ N ∧ Fintype.card (Packet n r (B * rounds n r h (12 * (C * N * d)))) < N ^ 8 := by
  intro N r d B
  have hw' : w < N := Nat.lt_two_pow_self
  have hr : 0 < r := by unfold r; positivity
  have ht (j : ℕ) (hj : j ≤ 16 * n) : r ^ j ≤ N := by
    unfold r N
    rw [← pow_mul]
    exact Nat.pow_le_pow_right (by decide)
      ((Nat.mul_le_mul_left _ hj).trans (Nat.div_mul_le_self w _))
  have hrN : r ≤ N := by simpa using ht 1 (by omega)
  have hdN : d ≤ N := Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.div_le_self w _)
  have hb : B ≤ N ^ 2 := by
    have hb' : B ≤ 3 * r + d := (Nat.div_le_self _ _).trans (Nat.sub_le _ _)
    nlinarith
  have hg : rounds n r h (12 * (C * N * d)) ≤ N ^ 3 := by
    unfold rounds
    calc
      _ ≤ (12 * C) * N * d + 1 := by rw [← mul_assoc, ← mul_assoc]; exact Nat.add_le_add_right (Nat.div_le_self _ _) 1
      _ ≤ (12 * C) * N * N + N * N := by gcongr; nlinarith
      _ = (12 * C + 1) * N * N := by ring
      _ ≤ N ^ 3 := by rw [pow_succ, pow_two]; gcongr; omega
  refine ⟨ht 6 (by omega), ?_⟩
  simp only [Packet, Template, Label, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin]
  calc
    _ ≤ N * N * (N ^ 2 * N ^ 3) := by have := ht n (by omega); gcongr
    _ = N ^ 7 := by ring
    _ < N ^ 8 := Nat.pow_lt_pow_right (by omega) (by decide)

theorem dispatch_scale (A : Expansion F n h) (hn : 2 ≤ n) (C k : ℕ) :
    ∀ᶠ w : ℕ in atTop,
      let N := 2 ^ w
      let r := 2 ^ (w / (16 * n))
      let d := 2 ^ (w / (32 * n))
      let l := N / 2048
      let B := (3 * r + d - 1) / d
      ∀ (fa : Machine.Ports N l l → Label n r) (M : Bank (Fin n)),
        let P := Format.prescribed d h (rounds n r h (12 * (C * N * d))) fa
        ∀ S : Controller P A hn M B,
          (∀ i, ∃ f, Install.Weight F f (N * w ^ k) ∧ S.Handles i f) →
          ∃ (U : Val (Machine.tape N l l) → Val .unit → F) (v : ℕ),
            S.Agrees U ∧ Net F (Machine.tape N l l) .unit U v ∧ v ≤ N * w ^ (max k 5 + 1) := by
  classical
  let c := Controller.dispatchCost n
  let t := ∑ s, ∑ i, A.cross s i
  filter_upwards [eventually_ge_atTop (100000000 + n + 12 * C + 8 + Fintype.card A.I + t + 6 * c)] with w hw
  intro N r d l B fa M P S hsite
  have hc (s) (i) : A.cross s i ≤ w := by
    have he : A.cross s i ≤ t := le_trans
      (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i))
      (Finset.single_le_sum (f := fun s => ∑ i, A.cross s i) (fun _ _ => Nat.zero_le _) (Finset.mem_univ s))
    omega
  have ⟨hr, hcount⟩ := packet_count w n C h hn (by omega)
  obtain ⟨U, v, hu, hnet, hv⟩ := S.dispatch
    (A.guard_size hn w (by omega) (by omega) (by omega) hc (by positivity) hr hcount) hsite
  refine ⟨U, v, hu, hnet, hv.trans ?_⟩
  have hw' : 0 < w := by omega
  let m := N * w ^ (max k 5)
  have hb (i : ℕ) (hi : i ≤ max k 5) : N * w ^ i ≤ m :=
    Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hw' hi)
  have h₁ := hb 5 (le_max_right k 5)
  have h₂ := hb k (le_max_left k 5)
  have h₃ : N ≤ m := Nat.le_mul_of_pos_right _ (by positivity)
  have : 0 < N := by unfold N; positivity
  calc
    _ ≤ c * (6 * m) := by apply Nat.mul_le_mul_left; change N * w ^ 5 + _ + _ + _ ≤ _; omega
    _ = (6 * c) * m := by ring
    _ ≤ w * m := Nat.mul_le_mul_right _ (by omega)
    _ = _ := by unfold m; rw [pow_succ]; ring

end Unification.OmegaNetworks.Processor
end

section
/-!
# Simultaneous arithmetic on valid inputs

The same circuit handles every setting in the indicated domain.
Registers are interpreted modulo their capacity. Only comparisons and
indirect reads need hypotheses about the sizes of their operands.
-/

namespace Unification.OmegaNetworks.Processor.Vector
open Coloring
variable {F S : Type} [Field F] {w : ℕ} {U : Coloring.Format}

abbrev Array (S : Type) (w : ℕ) := S → B w → ℕ

def fits (f : Array S w) := ∀ s i, f s i < 2 ^ w

def packed (F : Type) [Field F] (inp : S → U.obj) (f : Array S w) (c : ℕ) : Prop :=
  ∃ g, Coloring.Cheap F w w U (Perm w) g c ∧ ∀ s i, g (inp s) i = Fin.ofNat (2 ^ w) (f s i)

namespace packed

variable {inp : S → U.obj} {f g : Array S w} {m n : ℕ}

theorem mono (h : packed F inp f m) (le : m ≤ n) : packed F inp f n := by
  obtain ⟨a, ha, he⟩ := h
  exact ⟨a, ha.mono le, he⟩

theorem const (F : Type) [Field F] (inp : S → U.obj) (f : B w → ℕ)
    (hw : U.width ≤ 2 ^ w * (100 + w) ^ m) : packed F inp (fun _ => f) (m + 2) := by
  have h₁ : U.width ≤ 2 ^ w * (100 + w) ^ (m + 1) := hw.trans (by gcongr; omega)
  have h₂ : (Perm w).width ≤ 2 ^ w * (100 + w) ^ (m + 1) := by
    rw [Format.width_vec, Format.width_addr]
    exact Nat.mul_le_mul_left _ ((Nat.le_add_left _ _).trans (Nat.le_pow (by omega)))
  exact ⟨_, Cheap.const F h₁ h₂ (fun i => Fin.ofNat (2 ^ w) (f i)), fun _ _ => rfl⟩

theorem width (hf : packed F inp f m) : U.width ≤ 2 ^ w * (100 + w) ^ m := by
  obtain ⟨_, ⟨v, _, hv⟩, _⟩ := hf
  omega

theorem lookup (hf : packed F inp f m) (hg : packed F inp g n) :
    packed F inp (fun s i => f s (Fin.ofNat (2 ^ w) (g s i))) (max m n + 10) := by
  obtain ⟨a, ha, he⟩ := hf
  obtain ⟨b, hb, hi⟩ := hg
  have h := (ha.pair hb).comp (Cheap.lookup F w w (.addr w) le_rfl (by simp))
  exact ⟨_, h.mono (by omega), fun s i => by simp only [Function.comp_apply, hi, he]⟩

/-- A fixed unary table may be evaluated on every register at once. -/
theorem unary (hf : packed F inp f m) (h : fits f) (t : ℕ → ℕ) :
    packed F inp (fun s i => t (f s i)) (m + 12) := by
  have he := ((const F inp (fun i : B w => t i.val) hf.width).lookup hf).mono
    (n := m + 12) (by omega)
  convert he using 1
  funext s i
  exact congrArg t (Nat.mod_eq_of_lt (h s i)).symm

theorem add (hf : packed F inp f m) (hg : packed F inp g n) :
    packed F inp (fun s i => f s i + g s i) (max m n + 7) := by
  obtain ⟨a, ha, he⟩ := hf
  obtain ⟨b, hb, hi⟩ := hg
  have h : Coloring.Cheap F 0 w (.pair (.addr w) (.addr w)) (.addr w) (fun x => x.1 + x.2) 4 :=
    ⟨_, numeric_add F w, by simp only [Format.width_pair, Format.width_addr]; ring_nf; omega⟩
  refine ⟨_, (((ha.pair hb).zip).comp (Coloring.Cheap.map _ (fun _ => h))).mono (by omega), ?_⟩
  intro s i
  change a (inp s) i + b (inp s) i = _
  rw [he, hi]
  exact Fin.ext (Nat.add_mod _ _ _).symm

theorem select {t u : Array S w} {a b : ℕ}
    (hf : packed F inp f m) (hg : packed F inp g n)
    (ht : packed F inp t a) (hu : packed F inp u b) (h : fits f) (k : fits g) :
    packed F inp (fun s i => if f s i < g s i then t s i else u s i)
      (max (max m n) (max a b) + 12) := by
  obtain ⟨x, hx, hx'⟩ := hf
  obtain ⟨y, hy, hy'⟩ := hg
  obtain ⟨z, hz, hz'⟩ := ht
  obtain ⟨v, hv, hv'⟩ := hu
  have cmp : Coloring.Cheap F 0 w (.pair (.addr w) (.addr w)) .bit (fun x => decide (x.1 < x.2)) 3 :=
    ⟨_, numeric_lt F w, by simp only [Format.width_pair, Format.width_addr]; rw [Format.width_bit]; ring_nf; omega⟩
  have bit := ((hx.pair hy).zip).comp (Coloring.Cheap.map _ (fun _ => cmp))
  have step := (((hz.pair hv).zip.pair bit).zip).comp (Coloring.Cheap.map _ (fun _ => cheap_select F w))
  refine ⟨_, step.mono (by omega), ?_⟩
  intro s i
  simp only [Function.comp_apply, hx', hy', hz', hv', decide_eq_true_eq]
  change (if f s i % 2 ^ w < g s i % 2 ^ w then _ else _) = _
  rw [Nat.mod_eq_of_lt (h s i), Nat.mod_eq_of_lt (k s i)]
  split <;> rfl

end packed
end Unification.OmegaNetworks.Processor.Vector
end

section
/-! # Routing lanes to one of two computations by a fixed partition -/

namespace Unification.OmegaNetworks.Processor.Vector.packed
open Coloring

variable {F S I J K : Type} [Field F] {w c : ℕ} {U : Coloring.Format} {inp : S → U.obj}

/-- Both stages may use every lane. Empty index sets need no dummy input. -/
theorem casesOn (hw : 1 ≤ w) (f : S → K → I ⊕ J → ℕ) (idx : B w → K) (arg : B w → I ⊕ J)
    (h₁ : ∀ a : B w → I, packed F inp (fun s j => f s (idx j) (.inl (a j))) c)
    (h₂ : ∀ a : B w → J, packed F inp (fun s j => f s (idx j) (.inr (a j))) c) :
    packed F inp (fun s j => f s (idx j) (arg j)) (c + 14) := by
  classical
  rcases isEmpty_or_nonempty I with he|hi
  · let k := Sum.elim (isEmptyElim : I → J) id
    have h (x : I ⊕ J) : Sum.inr (k x) = x := by cases x; exact isEmptyElim ‹I›; rfl
    simpa only [Function.comp_apply, h] using (h₂ (k ∘ arg)).mono (n := c + 14) (by omega)
  rcases isEmpty_or_nonempty J with he|hj
  · let k := Sum.elim id (isEmptyElim : J → I)
    have h (x : I ⊕ J) : Sum.inl (k x) = x := by cases x; rfl; exact isEmptyElim ‹J›
    simpa only [Function.comp_apply, h] using (h₁ (k ∘ arg)).mono (n := c + 14) (by omega)
  let l := Sum.elim id (fun _ : J => hi.some)
  let r := Sum.elim (fun _ : I => hj.some) id
  let mask := Sum.elim (fun _ : I => 0) (fun _ : J => 1)
  have a := h₁ (l ∘ arg)
  have b := h₂ (r ∘ arg)
  have m := const F inp (mask ∘ arg) a.width
  have n := const F inp (fun _ => 1) a.width
  have hp : 1 < 2 ^ w := Nat.one_lt_pow (by omega) (by decide)
  have hf := m.select n a b (fun _ j => by cases h : arg j <;> simp [mask, h, hp])
    (fun _ _ => hp)
  convert hf.mono (n := c + 14) (by omega) using 1
  funext s j
  cases h : arg j <;> simp [l, r, mask, h]

end Unification.OmegaNetworks.Processor.Vector.packed
end

section
/-! # Indirect reads through fixed finite lookup tables -/

namespace Unification.OmegaNetworks.Processor.Vector.packed
open Coloring

variable {F S J : Type} [Field F] {w : ℕ} {U : Coloring.Format}
  {inp : S → U.obj} {c d : ℕ}

theorem reduce {f : Array S w} (h : packed F inp f c) :
    packed F inp (fun s i => f s i % 2 ^ w) c := by
  obtain ⟨t, ht, he⟩ := h
  exact ⟨t, ht, fun s i => (he s i).trans (Fin.ext (Nat.mod_mod _ _).symm)⟩

/-- A fixed indexing of the possible requests suffices. It is not
necessary to compute an inverse table from the input data. -/
theorem fetch [Nonempty J] (keys : S → B w → J) (idx : J ↪ B w) (f : S → J → ℕ)
    (hk : packed F inp (fun s i => (idx (keys s i)).val) c)
    (ht : ∀ key : B w → J, packed F inp (fun s i => f s (key i)) d) :
    packed F inp (fun s i => f s (keys s i)) (max d c + 10) := by
  classical
  let j := Function.invFun idx
  have hh := (ht j).lookup hk
  have he (s : S) (i : B w) : Fin.ofNat (2 ^ w) (idx (keys s i)).val = idx (keys s i) :=
    Fin.ext (Nat.mod_eq_of_lt (Fin.isLt _))
  have hi (k : J) : j (idx k) = k := Function.leftInverse_invFun idx.injective _
  simpa only [he, hi] using hh

end Unification.OmegaNetworks.Processor.Vector.packed
end

section
/-! # Converting circuits on named bits into packed word arrays -/

namespace Unification.OmegaNetworks.Processor.Vector
open Install Coloring

abbrev raw (I : Type) [Fintype I] : Coloring.Format := ⟨I → Bool, I, .refl _⟩

variable {F S I J : Type} [Field F] [Fintype I] [Fintype J] {w : ℕ}
  {inp : S → I → Bool} {f : Array S w} {m c : ℕ}

theorem packed.of_net (k : (I → Bool) → B w × slots (word w) → Bool)
    (hk : BNet F k m) (hc : Fintype.card I + 2 ^ w * w + m ≤ 2 ^ w * (100 + w) ^ c)
    (he : ∀ s j b, k (inp s) (j, b) = digits w (f s j) b) :
    packed (U := raw I) F inp f c := by
  refine ⟨(Perm w).code.symm ∘ k, ⟨m, ?_, ?_⟩, ?_⟩
  · simpa only [Circuit, Function.comp_def, Equiv.apply_symm_apply, raw, Equiv.refl_symm, Equiv.refl_apply] using hk
  · simpa [raw, Perm] using hc
  · intro s i
    change Control.decode w (fun t => k (inp s) (i, t)) = _
    simp only [he, digits, Equiv.apply_symm_apply]

theorem packed.reshape (k : (I → Bool) → J × slots (word w) → Bool) (idx : B w → J)
    (hk : BNet F k m) (hc : Fintype.card I + 4 * 2 ^ w * w + Fintype.card J * w + m ≤ 2 ^ w * (100 + w) ^ c)
    (he : ∀ s j b, k (inp s) (idx j, b) = digits w (f s j) b) :
    packed (U := raw I) F inp f c := by
  let e : B w × slots (word w) → J × slots (word w) := Prod.map idx id
  have h := hk.comp ((BNet.id F _).pull e)
  refine packed.of_net _ h ?_ he
  simp only [Fintype.card_prod, Fintype.card_fin, card_slots, wd_word]
  nlinarith only [hc]

theorem packed.unpack {U : Coloring.Format} {inp : S → U.obj}
    (h : packed F inp f c) (idx : J → B w) :
    ∃ k : (U.pins → Bool) → (J × slots (word w)) → Bool,
      BNet F k (2 ^ w * (100 + w) ^ c + 3 * Fintype.card J * w) ∧
      ∀ s j b, k (U.code (inp s)) (j, b) = digits w (f s (idx j)) b := by
  obtain ⟨g, ⟨m, hg, hm⟩, he⟩ := h
  let e : J × slots (word w) → B w × slots (word w) := Prod.map idx id
  have t := BNet.comp hg ((BNet.id F _).pull e)
  refine ⟨_, t.mono ?_, fun s j b => ?_⟩
  · simp only [Fintype.card_prod, Fintype.card_fin, card_slots, wd_word, Perm, Format.width_vec,
      Format.width_addr] at hm ⊢
    nlinarith only [hm]
  · simp only [Function.comp_apply, id_eq, Equiv.symm_apply_apply]
    change (Control.decode w).symm (g (inp s) (idx j)) b = _
    rw [he]
    rfl

end Unification.OmegaNetworks.Processor.Vector
end

section
/-! # Row sums of small square arrays of channel lengths -/

namespace Unification.OmegaNetworks.Processor.Vector

open Coloring Install
variable {F S : Type} [Field F] {w R : ℕ} [NeZero R]

abbrev Pair (R : ℕ) := Fin R × Fin R

def index (w : ℕ) (p : Pair R) : B w := Fin.ofNat (2 ^ w) (p.1.val * R + p.2.val)

def atPair (R : ℕ) [NeZero R] (i : B w) : Pair R :=
  finProdFinEquiv.symm (Fin.ofNat (R * R) i.val)

theorem pair_index (hw : R ^ 2 ≤ 2 ^ w) (p : Pair R) : atPair R (index w p) = p := by
  apply finProdFinEquiv.injective
  simp only [atPair, Equiv.apply_symm_apply]
  apply Fin.ext
  have he : p.1.val * R + p.2.val = (finProdFinEquiv p).val := by
    change _ = p.2.val + R * p.1.val
    ring
  change (p.1.val * R + p.2.val) % 2 ^ w % (R * R) = _
  rw [he, Nat.mod_eq_of_lt ((finProdFinEquiv p).isLt.trans_le (by rwa [pow_two] at hw)),
    Nat.mod_eq_of_lt (finProdFinEquiv p).isLt]

def matrix (w : ℕ) (f : S → Fin R → Fin R → ℕ) : Array S w :=
  fun s i => f s (atPair R i).1 (atPair R i).2

theorem matrix_index (hw : R ^ 2 ≤ 2 ^ w) (f : S → Fin R → Fin R → ℕ) (s : S) (u v : Fin R) :
    matrix w f s (Fin.ofNat (2 ^ w) (u.val * R + v.val)) = f s u v := by
  change matrix w f s (index w (u, v)) = _
  rw [matrix, pair_index hw]

abbrev Cell (R w : ℕ) := Pair R × slots (word w)

private def decode (x : Cell R w → Bool) (p : Pair R) := (Control.decode w (fun k => x (p, k))).val

omit [NeZero R] in
private theorem decoded (F : Type) [Field F] (p : Pair R) :
    Register F w (fun x => decode (w := w) x p) (Fintype.card (Cell R w) + 3 * w) := by
  have hp := (BNet.id F (slots (word w))).pull (fun i => (p, i))
  unfold Register
  have he (x : Cell R w → Bool) : digits w (decode x p) = fun i => x (p, i) := by
    unfold digits decode
    rw [show Fin.ofNat (2 ^ w) (Control.decode w (fun k => x (p, k))).val =
      Control.decode w (fun k => x (p, k)) from Fin.ext (Nat.mod_eq_of_lt (Fin.isLt _))]
    exact (Control.decode w).symm_apply_apply _
  simp only [he]
  exact hp.mono (by unfold Cell; rw [card_slots, wd_word]; omega)

def prefixWords (x : Cell R w → Bool) (p : Pair R) :=
  ∑ j : Fin R, if j < p.2 then decode x (p.1, j) else 0

theorem prefixWords_net :
    BNet F (fun (x : Cell R w → Bool) (q : Cell R w) => digits w (prefixWords x q.1) q.2)
      (100000 * R ^ 5 * (w + 1)) := by
  let T := Fintype.card (Cell R w)
  have hj (p : Pair R) (j : Fin R) :
      Register F w (fun x : Cell R w → Bool => if j < p.2 then decode x (p.1, j) else 0)
        (T + 16 * w) := by
    by_cases h : j < p.2
    · simp only [ite_eq_left h]
      exact (decoded F _).mono (by omega)
    · simp only [ite_eq_right h]
      exact Register.const _
  have hp (p : Pair R) := Register.sum _ (hj p)
  apply (BNet.collect _ hp).mono
  have ht : Fintype.card (Cell R w) = R ^ 2 * w := by simp [Cell, Pair, pow_two]
  have hr : 1 ≤ R := NeZero.pos R
  have hR : R ^ 2 ≤ R ^ 5 := Nat.pow_le_pow_right hr (by decide)
  have h₁ : 1 ≤ R ^ 2 := Nat.one_le_pow _ _ hr
  have hh : w ≤ R ^ 2 * w := Nat.le_mul_of_pos_left _ h₁
  unfold T
  rw [ht, show Fintype.card (Pair R) = R ^ 2 by simp [Pair, pow_two], Fintype.card_fin]
  calc
    _ ≤ R ^ 5 * w + R ^ 2 * (2 * (R ^ 2 * w) + (2 * R) * (40000 * R ^ 2 * (w + 1))) := by
      gcongr
      · omega
      · nlinarith only [hh, h₁]
    _ ≤ _ := by
      have h : R ^ 4 * w ≤ R ^ 5 * w := Nat.mul_le_mul_right _ (Nat.pow_le_pow_right hr (by decide))
      nlinarith only [h, Nat.zero_le (R ^ 5 * w), Nat.zero_le (R ^ 5)]

omit [NeZero R] in
theorem prefixWords_eq (x : Cell R w → Bool) (g : Pair R → ℕ) (p : Pair R)
    (h : ∀ q k, x (q, k) = digits w (g q) k) (hb : ∀ q, g q < 2 ^ w) :
    prefixWords x p = ∑ j ∈ Finset.Iio p.2, g (p.1, j) := by
  unfold prefixWords decode
  simp only [h, digits, Equiv.apply_symm_apply, Fin.val_ofNat, Nat.mod_eq_of_lt (hb _)]
  rw [← Finset.sum_filter, show Finset.univ.filter (fun j : Fin R => j < p.2) = Finset.Iio p.2 by
    ext; simp]

end Unification.OmegaNetworks.Processor.Vector
end

section
/-! # Loading bits into word lanes and checking simultaneous assertions -/

namespace Unification.OmegaNetworks.Processor.Vector.packed

open Install Coloring
variable {F S I : Type} [Field F] [Fintype I] {w c : ℕ}

private theorem slack (w c : ℕ) :
    2 * (2 ^ w * (100 + w) ^ c) + 35 * (2 ^ w * w) + 1 ≤ 2 ^ w * (100 + w) ^ (c + 2) := by
  let T := 2 ^ w * (100 + w) ^ c
  have hh : 2 ^ w ≤ T := Nat.le_mul_of_pos_right _ (by positivity)
  have ht : 0 < T := by unfold T; positivity
  rw [pow_add, ← mul_assoc (2 ^ w)]
  calc
    _ ≤ 2 * T + 35 * (T * w) + T := by gcongr; omega
    _ = T * (3 + 35 * w) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ (by nlinarith)

theorem named (F : Type) [Field F] (inp : S → I → Bool) (idx : B w → I)
    (hi : Fintype.card I ≤ 2 ^ w * (100 + w) ^ c) :
    packed (U := raw I) F inp (fun s i => (inp s (idx i)).toNat) (c + 2) := by
  let k (x : I → Bool) (i : B w × slots (word w)) := digits w (x (idx i.1)).toNat i.2
  have hd : Depends k 1 := by
    intro i
    refine ⟨{idx i.1}, by simp, fun x y h => ?_⟩
    unfold k
    rw [h _ (Finset.mem_singleton_self _)]
  refine of_net k (hd.bnet F) ?_ (fun _ _ _ => rfl)
  simp only [Fintype.card_prod, Fintype.card_fin, card_slots, wd_word]
  rw [show localCost 1 = 34 by decide]
  have := slack w c
  omega

open Classical in
private theorem equal (z : I → Bool) :
    BNet F (fun x => fun _ : Unit => decide (x = z)) (10 * Fintype.card I + 1) := by
  let a := word (Fintype.card I)
  let e : I ≃ slots (word (Fintype.card I)) := Fintype.equivOfCardEq (by simp)
  let r := (bits a).trans (e.symm.arrowCongr (.refl Bool))
  apply BNet.of_layout (a := a) (b := .bit) e (.refl Unit)
  have h := Control.equal_net F a (r.symm z)
  change DNet F a .bit (fun x => decide (r x = z)) _
  simpa only [r.eq_symm_apply, a, wd_word] using h

theorem conjunction {inp : S → I → Bool} {f : Array S w} (hw : 1 ≤ w)
    (h : packed (U := raw I) F inp f c) (hfit : fits f) :
    ∃ b : (I → Bool) → Unit → Bool, BNet F b (2 ^ w * (100 + w) ^ (c + 2)) ∧
      ∀ s, b (inp s) () = decide (∀ i, f s i = 1) := by
  classical
  obtain ⟨k, hk, he⟩ := h.unpack id
  let z (i : B w × slots (word w)) := digits w 1 i.2
  have H := hk.comp (equal (F := F) z)
  refine ⟨_, H.mono ?_, fun s => ?_⟩
  · simp only [Fintype.card_prod, Fintype.card_fin, card_slots, wd_word]
    rw [mul_assoc 3]
    have := slack w c
    omega
  · simp only [Function.comp_apply, decide_eq_decide]
    have hm : 1 < 2 ^ w := Nat.one_lt_pow (by omega) (by decide)
    change k (inp s) = z ↔ _
    have hv (i j) : k (inp s) (i, j) = digits w (f s i) j := he s i j
    constructor
    · intro h i
      have hd : digits w (f s i) = digits w 1 := funext fun j =>
        (hv i j).symm.trans (congrFun h (i, j))
      have := congrArg Fin.val ((Control.decode w).symm.injective hd)
      simpa only [Fin.val_ofNat, Nat.mod_eq_of_lt (hfit s i), Nat.mod_eq_of_lt hm] using this
    · intro h
      funext ⟨i, j⟩
      rw [hv, h]

end Unification.OmegaNetworks.Processor.Vector.packed
end

section
/-!
# Static tables indexed by two smaller keys

A worker number and a local record number can jointly index a table
even when the record is used many times. The product of the two key
ranges must fit in the shared array.
-/

namespace Unification.OmegaNetworks.Processor.Vector.packed
open Coloring

variable {F S : Type} [Field F] {w m n : ℕ} {U : Coloring.Format}
  {inp : S → U.obj} {f g : Array S w} {c d : ℕ}

theorem binary (a : ℕ → ℕ → ℕ) (hw : m * n ≤ 2 ^ w)
    (hf : packed F inp f c) (hg : packed F inp g d)
    (hm : ∀ s i, f s i < m) (hn : ∀ s i, g s i < n) :
    packed F inp (fun s i => a (f s i) (g s i)) (max c d + 32) := by
  have hw' : fits f := fun s i => (hm s i).trans_le
    ((Nat.le_mul_of_pos_right _ (Nat.zero_lt_of_lt (hn s i))).trans hw)
  have he : fits (fun s i => f s i * n + g s i) := by
    intro s i
    exact (Nat.add_lt_add_left (hn s i) _).trans_le
      (by rw [← Nat.succ_mul]; exact (Nat.mul_le_mul_right _ (hm s i)).trans hw)
  have ha := ((hf.unary hw' (·*n)).add hg).unary he (fun x => a (x / n) (x % n))
  convert ha.mono (n := max c d + 32) (by omega) using 1
  funext s i
  have hpos : 0 < n := Nat.zero_lt_of_lt (hn s i)
  rw [mul_comm (f s i), Nat.mul_add_div hpos, Nat.div_eq_of_lt (hn s i), add_zero,
    Nat.mul_add_mod, Nat.mod_eq_of_lt (hn s i)]

theorem named_table {A B : Type} [Fintype A] [Fintype B] [Nonempty A] [Nonempty B]
    (a : A → B → ℕ) (ha : Fintype.card A * Fintype.card B ≤ 2 ^ w)
    (x : S → Coloring.B w → A) (y : S → Coloring.B w → B)
    (p : A ≃ Fin (Fintype.card A)) (q : B ≃ Fin (Fintype.card B))
    (hp : packed F inp (fun s i => (p (x s i)).val) c)
    (hq : packed F inp (fun s i => (q (y s i)).val) d) :
    packed F inp (fun s i => a (x s i) (y s i)) (max c d + 32) := by
  let _ : NeZero (Fintype.card A) := ⟨Fintype.card_ne_zero⟩
  let _ : NeZero (Fintype.card B) := ⟨Fintype.card_ne_zero⟩
  have h := binary (fun u v => a (p.symm (Fin.ofNat _ u)) (q.symm (Fin.ofNat _ v)))
    ha hp hq (fun _ _ => Fin.isLt _) (fun _ _ => Fin.isLt _)
  have he {m : ℕ} [NeZero m] (i : Fin m) : Fin.ofNat m i.val = i :=
    Fin.ext (Nat.mod_eq_of_lt i.isLt)
  simpa only [he, Equiv.symm_apply_apply] using h

end Unification.OmegaNetworks.Processor.Vector.packed
end

section
/-! # Changing the input and the lane indexing of a packed computation -/

namespace Unification.OmegaNetworks.Processor.Vector.packed
open Coloring
variable {F S T I J : Type} [Field F] [Fintype I] [Fintype J] {w c : ℕ}
  {inp : S → I → Bool} {f : Array S w}

theorem lift (h : packed (U := raw I) F inp f c)
    (inp' : T → J → Bool) (k : T → S) (p : I → J) (hi : Fintype.card J ≤ 2 ^ w)
    (he : ∀ t, inp' t ∘ p = inp (k t)) :
    packed (U := raw J) F inp' (fun t => f (k t)) (c + 2) := by
  have hw : (raw J).width ≤ 2 ^ w * (100 + w) ^ c :=
    hi.trans (Nat.le_mul_of_pos_right _ (by positivity))
  have hp := Cheap.project F (f := fun (x : (raw J).obj) => (x ∘ p : (raw I).obj))
    hw h.width p (fun _ _ => rfl)
  obtain ⟨a, ha, hf⟩ := h
  refine ⟨_, (hp.comp ha).mono (by omega), ?_⟩
  intro t i
  change a (inp' t ∘ p) i = _
  rw [he]
  exact hf _ _

/-- Renumber a packed domain by any static function. -/
theorem remap {D : Type} {U : Coloring.Format} {inp : S → U.obj}
    (a : S → B w → D) (idx : D ↪ B w) (ha : packed F inp (fun s j => (idx (a s j)).val) c)
    (fn : D → ℕ) : packed F inp (fun s j => fn (a s j)) (c + 12) := by
  classical
  let g (k : ℕ) := Function.extend idx fn (fun _ => 0) (Fin.ofNat (2 ^ w) k)
  have h := ha.unary (fun _ _ => Fin.isLt _) g
  have he (s : S) (j : B w) : g (idx (a s j)).val = fn (a s j) := by
    unfold g
    rw [show Fin.ofNat (2 ^ w) (idx (a s j)).val = idx (a s j) from
      Fin.ext (Nat.mod_eq_of_lt (Fin.isLt _))]
    exact idx.injective.extend_apply _ _ _
  simpa only [he] using h

end Unification.OmegaNetworks.Processor.Vector.packed
end

section
/-! # Returning named Boolean results from a packed calculation -/

namespace Unification.OmegaNetworks.Processor.Vector.packed
open Coloring Install
variable {F S I J : Type} [Field F] [Fintype I] [Fintype J] {w c : ℕ}
  {inp : S → I → Bool}

private theorem read_flag (hw : 1 ≤ w) :
    ∃ (k : slots (word w)) (t : Bool → Bool), ∀ b : Bool, t (digits w b.toNat k) = b := by
  have hz : 1 < 2 ^ w := Nat.one_lt_pow (by omega) (by decide)
  have hn : digits w 0 ≠ digits w 1 := by
    intro he
    have := congrArg Fin.val ((Control.decode w).symm.injective he)
    simp only [Fin.val_ofNat, Nat.zero_mod, Nat.mod_eq_of_lt hz] at this
    omega
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hn
  exact ⟨i, fun a => decide (a = digits w 1 i), by rintro (_|_) <;> simp [hi]⟩

/-- If the register in each lane represents a bit, any fixed naming
of the requested bits can be used for the output of the circuit. -/
theorem output (hw : 1 ≤ w) (hi : Fintype.card I ≤ 2 ^ w) (hj : Fintype.card J ≤ 2 ^ w)
    (f : S → J → Bool)
    (hf : ∀ ix : B w → J, packed (U := raw I) F inp (fun s j => (f s (ix j)).toNat) c) :
    ∃ t, BNet F t (2 ^ w * (100 + w) ^ (c + 2)) ∧ ∀ s, t (inp s) = f s := by
  classical
  have hsize : 2 ^ w * (100 + w) ^ c + 4 * Fintype.card J * w + 34 * Fintype.card J ≤ 2 ^ w * (100 + w) ^ (c + 2) := by
    have hc : 1 ≤ (100 + w) ^ c := Nat.one_le_pow _ _ (by omega)
    calc
      _ ≤ 2 ^ w * (100 + w) ^ c + 4 * 2 ^ w * w + 34 * 2 ^ w := by gcongr
      _ = 2 ^ w * ((100 + w) ^ c + (4 * w + 34)) := by ring
      _ ≤ 2 ^ w * ((100 + w) ^ c * (1 + (4 * w + 34))) := by
        rw [mul_add ((100 + w) ^ c), mul_one]
        gcongr
        exact Nat.le_mul_of_pos_left _ hc
      _ ≤ _ := by rw [pow_add]; gcongr; nlinarith
  cases isEmpty_or_nonempty J
  · have hd : Depends (fun (_ : I → Bool) (_ : J) => false) 0 :=
      fun _ => ⟨∅, by simp, fun _ _ _ => rfl⟩
    refine ⟨_, (hd.bnet F).mono ?_, fun _ => Subsingleton.elim _ _⟩
    simpa only [Fintype.card_eq_zero, mul_zero, add_zero] using
      hi.trans (Nat.le_mul_of_pos_right _ (by positivity : 0 < (100 + w) ^ (c + 2)))
  · obtain ⟨idx⟩ : Nonempty (J ↪ B w) := Function.Embedding.nonempty_of_card_le (by simpa using hj)
    obtain ⟨k, t, he⟩ := read_flag hw
    obtain ⟨g, hg, hg'⟩ := (hf (Function.invFun idx)).unpack idx
    let a (x : J × slots (word w) → Bool) (j : J) := t (x (j, k))
    have ha : Depends a 1 := fun j => ⟨{(j, k)}, by simp, fun x y h => congrArg t (h _ (by simp))⟩
    refine ⟨_, (hg.comp (ha.bnet F)).mono ?_, fun s => funext fun j => ?_⟩
    · rw [Fintype.card_prod, card_slots, wd_word]
      rw [show localCost 1 = 34 by decide]
      exact le_trans (le_of_eq (by ring)) hsize
    · have h := hg' s j k
      rw [Function.leftInverse_invFun idx.injective j] at h
      exact (congrArg t h).trans (he _)

end Unification.OmegaNetworks.Processor.Vector.packed
end
