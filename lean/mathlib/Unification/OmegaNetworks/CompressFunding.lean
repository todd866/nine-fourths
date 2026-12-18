-- SPDX-License-Identifier: Apache-2.0
-- Adapted to the local network namespace and list estimates.
import Unification.OmegaNetworks.CompressExpense

/-!
# Sizes that can be absorbed by the grouping parameter

When the gain exponent is positive the number of rounds tends to
infinity. The stack depth and reserved block height grow at most
quadratically in this number, uniformly over suitable levels.
-/

noncomputable section
namespace Unification.OmegaNetworks.Compression.Rounds.Levels
open Filter

variable {δ : ℝ} {p : Design δ} {M n T₀ : ℕ} {a b ξ : ℝ} (v : Levels p M)

def box (c : ℕ) := 2 ^ (c * (v.j + 1))
def span := 100 + v.stack + p.growth * v.j + v.blocks + v.height

theorem box_mono {s t : ℕ} (h : s ≤ t) : v.box s ≤ v.box t :=
  Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_right _ h)

variable {v}

theorem Suits.box_le (hs : v.Suits n T₀ a b ξ) (c : ℕ) (ha : 4 * a * c ≤ 1) :
    v.box c ≤ Nat.clog 2 n := by
  obtain ⟨hj, hh, _, _, _, _, _, _, ht, _⟩ := hs
  let h : ℝ := Nat.clog 2 n
  have hD : (1 : ℝ) ≤ p.D := by exact_mod_cast (show 1 ≤ p.D by have := p.large; omega)
  have hx : (2 : ℝ) ^ v.j ≤ h ^ (2 * a) :=
    (pow_le_pow_right₀ (by norm_num) (Nat.le_mul_of_pos_left _ p.gain_pos)).trans
      ((le_mul_of_one_le_left (by positivity) hD).trans ht)
  have he : c * (v.j + 1) ≤ v.j * (2 * c) := by
    calc
      _ ≤ c * (2 * v.j) := Nat.mul_le_mul_left _ (by omega)
      _ = _ := by ring
  have ht' : (2 : ℝ) ^ (c * (v.j + 1)) ≤ h := calc
    _ ≤ (2 ^ v.j : ℝ) ^ (2 * c) := by rw [← pow_mul]; exact pow_le_pow_right₀ (by norm_num) he
    _ ≤ (h ^ (2 * a)) ^ (2 * c) := pow_le_pow_left₀ (by positivity) hx _
    _ = h ^ (4 * a * c) := by rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith : 0 ≤ h)]; push_cast; ring_nf
    _ ≤ h := (Real.rpow_le_rpow_of_exponent_le hh.le ha).trans_eq (Real.rpow_one _)
  unfold h at ht'
  unfold box
  exact_mod_cast ht'

theorem eventually_rounds (p : Design δ) (M : ℕ) (ha : 0 < a) (j : ℕ) :
    ∀ᶠ n : ℕ in atTop, ∀ (v : Levels p M) (T₀ : ℕ) (b ξ : ℝ), v.Suits n T₀ a b ξ → j ≤ v.j := by
  filter_upwards [((tendsto_rpow_atTop ha).comp Shaving.tendsto_height).eventually_ge_atTop
    ((2 : ℝ) ^ (p.gain * j))] with n hn v T₀ b ξ hs
  obtain ⟨_, _, _, _, _, _, _, hx, _⟩ := hs
  have he := (pow_le_pow_iff_right₀ (by norm_num : (1 : ℝ) < 2)).mp (hn.trans hx)
  exact Nat.le_of_mul_le_mul_left he p.gain_pos

private theorem Suits.linear (hs : v.Suits n T₀ a b ξ) (hb : b ≤ 1)
    {k : ℕ} (hak : 1 ≤ a * k) : v.stack ≤ 1 + p.gain * v.j * k ∧ v.height ≤ 1 + p.gain * v.j * k := by
  obtain ⟨_, hh, _, he, _, ht, _, hg, _⟩ := hs
  let h : ℝ := Nat.clog 2 n
  have hx : h ≤ (2 : ℝ) ^ (p.gain * v.j * k) := calc
    h ≤ h ^ (a * k) := by simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hh.le hak
    _ = (h ^ a) ^ k := by rw [Real.rpow_mul (by linarith : 0 ≤ h), Real.rpow_natCast]
    _ ≤ ((2 : ℝ) ^ (p.gain * v.j)) ^ k := pow_le_pow_left₀ (by positivity) hg _
    _ = _ := (pow_mul ..).symm
  have hp : 2 * h ≤ (2 : ℝ) ^ (1 + p.gain * v.j * k) := by rw [pow_add, pow_one]; gcongr
  have hq : h ^ b ≤ h := (Real.rpow_le_rpow_of_exponent_le hh.le hb).trans_eq (Real.rpow_one _)
  have ht' := ht.trans ((mul_le_mul_of_nonneg_left hq (by norm_num)).trans hp)
  exact ⟨(pow_le_pow_iff_right₀ (by norm_num)).mp ht', (pow_le_pow_iff_right₀ (by norm_num)).mp (he.trans hp)⟩

theorem Suits.span_square (hs : v.Suits n T₀ a b ξ) (hb : b ≤ 1)
    {k : ℕ} (hak : 1 ≤ a * k) :
    v.span ≤ (100 + 2 * (1 + p.gain * k) + p.growth + M * (1 + p.gain * k) + 2 * p.steps * p.groupRate) * v.j ^ 2 := by
  let c := 1 + p.gain * k
  have hv := hs.1
  have h₂ : v.j ≤ v.j ^ 2 := Nat.le_self_pow (by decide) _
  have h₁ : 1 ≤ v.j ^ 2 := hv.trans_le h₂
  obtain ⟨ht, hh⟩ := hs.linear hb hak
  have he : 1 + p.gain * v.j * k ≤ c * v.j ^ 2 := by
    rw [show p.gain * v.j * k = p.gain * k * v.j by ring, show c = 1 + p.gain * k from rfl, add_mul, one_mul]
    exact Nat.add_le_add h₁ (Nat.mul_le_mul_left _ h₂)
  have hg : p.steps * v.j * v.group ≤ p.steps * p.groupRate * 2 * v.j ^ 2 := by
    unfold group
    calc
      _ ≤ p.steps * v.j * (p.groupRate * (2 * v.j)) := by gcongr; omega
      _ = _ := by ring
  unfold span blocks remaining
  calc
    _ ≤ 100 * v.j ^ 2 + c * v.j ^ 2 + p.growth * v.j ^ 2 + (M * (c * v.j ^ 2) + p.steps * p.groupRate * 2 * v.j ^ 2) + c * v.j ^ 2 := by
      have hstack := ht.trans he
      have hheight := hh.trans he
      have hcst : 100 ≤ 100 * v.j ^ 2 := Nat.le_mul_of_pos_right _ h₁
      gcongr
    _ = _ := by unfold c; ring

theorem eventually_span (p : Design δ) (M : ℕ) (ha : 0 < a) (A : ℕ) :
    ∀ᶠ n : ℕ in atTop, ∀ (v : Levels p M) (T₀ : ℕ) (b ξ : ℝ), b ≤ 1 →
      v.Suits n T₀ a b ξ → A * v.span ≤ 2 ^ v.j := by
  obtain ⟨k, hk⟩ := exists_nat_ge (1 / a)
  have hak : 1 ≤ a * k := by rw [mul_comm]; exact (div_le_iff₀ ha).mp hk
  let c := 1 + p.gain * k
  let f := A * (100 + 2 * c + p.growth + M * c + 2 * p.steps * p.groupRate)
  have he : ∀ᶠ j : ℕ in atTop, f * j ^ 2 ≤ 2 ^ j := by
    have hx := (isLittleO_pow_const_const_pow_of_one_lt (R := ℝ) 2
      (by norm_num : (1 : ℝ) < 2)).const_mul_left (f : ℝ)
    filter_upwards [hx.eventuallyLE] with j hj
    have he : (f : ℝ) * (j : ℝ) ^ 2 ≤ (2 : ℝ) ^ j := (le_abs_self _).trans (by simpa using hj)
    exact_mod_cast he
  obtain ⟨j, hj⟩ := eventually_atTop.mp he
  filter_upwards [eventually_rounds p M ha j] with n hn v T₀ b ξ hb hs
  refine le_trans ?_ (hj _ (hn v T₀ b ξ hs))
  unfold f
  rw [mul_assoc]
  exact Nat.mul_le_mul_left A (hs.span_square hb hak)

end Unification.OmegaNetworks.Compression.Rounds.Levels
end

/-! # Grouping slack and the address space at intermediate rounds -/

noncomputable section
namespace Unification.OmegaNetworks.Compression.Rounds.Levels
open Filter

variable {δ : ℝ} {p : Design δ} {M : ℕ} (v : Levels p M)

structure Fits (n A C : ℕ) : Prop where
  positive : 0 < v.j
  span : (A + 4) * v.span ≤ 2 ^ v.j
  group : 2 ^ v.group ≤ Nat.clog 2 n
  small : v.box C ≤ Nat.clog 2 n
  height : Nat.clog 2 n ≤ 2 ^ v.height

theorem eventually_fits (p : Design δ) (M A C : ℕ) {a : ℝ} (ha : 0 < a)
    (hsize : 4 * a * (p.groupRate + C : ℕ) ≤ 1) :
    ∀ᶠ n : ℕ in atTop, ∀ (v : Levels p M) (T₀ : ℕ) (b ξ : ℝ), b ≤ 1 →
      v.Suits n T₀ a b ξ → v.Fits n A C := by
  filter_upwards [eventually_span p M ha (A + 4)] with n hn v T₀ b ξ hb hv
  have h := hv.box_le _ hsize
  refine ⟨hv.1, hn v T₀ b ξ hb hv, (v.box_mono (Nat.le_add_right ..)).trans h,
    (v.box_mono (Nat.le_add_left ..)).trans h, ?_⟩
  exact_mod_cast hv.2.2.1

end Unification.OmegaNetworks.Compression.Rounds.Levels
end

/-! # A polylogarithmic bound on payload-index lengths -/

noncomputable section
namespace Unification.OmegaNetworks.Compression.Rounds.Levels
open Filter

variable {δ : ℝ}

theorem eventual_span_log (p : Design δ) (M extra : ℕ) {a : ℝ} (ha : 0 < a) (ha' : a ≤ 1) :
    ∃ J : ℝ, 0 ≤ J ∧ ∀ᶠ n : ℕ in atTop, ∀ (v : Levels p M) (T₀ : ℕ) (b ξ : ℝ),
      b ≤ 1 → v.Suits n T₀ a b ξ →
      ((v.span + extra : ℕ) : ℝ) ≤ J * (Real.log (Nat.clog 2 n)) ^ 2 := by
  obtain ⟨k, hk⟩ := exists_nat_ge (1 / a)
  have hak : 1 ≤ a * k := by rw [mul_comm]; exact (div_le_iff₀ ha).mp hk
  let c : ℕ := 100 + 2 * (1 + p.gain * k) + p.growth + M * (1 + p.gain * k) + 2 * p.steps * p.groupRate
  let d : ℝ := 2 / Real.log 2
  let J : ℝ := (c : ℝ) * d ^ 2 + extra
  have hJ : 0 ≤ J := by unfold J; positivity
  have hl := (Real.tendsto_log_atTop.comp Shaving.tendsto_height).eventually_ge_atTop 1
  refine ⟨J, hJ, ?_⟩
  filter_upwards [hl] with n hn v T₀ b ξ hb ok
  let h : ℝ := Nat.clog 2 n
  change 1 ≤ Real.log h at hn
  have logs : 0 ≤ Real.log h := zero_le_one.trans hn
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hj : (v.j : ℝ) ≤ d * Real.log h := ok.rounds_log ha'
  have ha1 : 1 ≤ (Real.log h) ^ 2 := one_le_pow₀ hn
  have hs : (v.span : ℝ) ≤ (c : ℝ) * (v.j : ℝ) ^ 2 := by
    have := ok.span_square hb hak
    change v.span ≤ c * v.j ^ 2 at this
    exact_mod_cast this
  push_cast
  calc
    _ ≤ (c : ℝ) * (v.j : ℝ) ^ 2 + extra := add_le_add hs le_rfl
    _ ≤ (c : ℝ) * (d * Real.log h) ^ 2 + (extra : ℝ) * (Real.log h) ^ 2 :=
      add_le_add (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hj _) (by positivity))
        (le_mul_of_one_le_right (by positivity) ha1)
    _ = _ := by unfold J; ring

end Unification.OmegaNetworks.Compression.Rounds.Levels
end

section
namespace Unification.OmegaNetworks.Compression.Rounds
variable {δ : ℝ}

theorem Design.small_exponent (p : Design δ) {C q : ℕ} (hq : 2 * C + 1 ≤ q)
    {a β : ℝ} (ha : 0 < a) (hβ : β ≤ 1 / 2) (h : (p.groupRate + p.groupRate * q + 1 : ℕ) * a < β) :
    4 * a * (p.groupRate + C : ℕ) ≤ 1 := by
  have hg : 1 ≤ p.groupRate := by unfold Design.groupRate; have := p.overhead_large; omega
  have hn : 2 * (p.groupRate + C) ≤ p.groupRate + p.groupRate * q + 1 := by
    nlinarith only [Nat.mul_le_mul_left p.groupRate hq, Nat.mul_le_mul_right C hg]
  have hh := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hn : (_ : ℝ) ≤ _) ha.le
  push_cast at hh h ⊢
  linarith

end Unification.OmegaNetworks.Compression.Rounds
end

/-! # Simultaneous cutoff for the chosen stage parameters -/

noncomputable section
namespace Unification.OmegaNetworks.Compression.Rounds.Levels

open Filter

variable {δ : ℝ} {p : Design δ}

theorem funded_levels (p : Design δ) (M B C T₀ extra margin : ℕ)
    {a b ξ : ℝ} (hδ : δ ≤ 1) (ha : 0 < a) (ha' : a ≤ 1)
    (hb : 0 < b) (hb' : b ≤ 1) (hξ : 0 < ξ)
    (small : 4 * a * (p.groupRate + C : ℕ) ≤ 1) :
    ∃ J : ℝ, 0 ≤ J ∧ ∀ᶠ n : ℕ in atTop,
      2 ≤ (Nat.clog 2 n : ℝ) ∧ 1 ≤ Real.log (Nat.clog 2 n) ∧
      ∃ v : Levels p M, v.Suits n T₀ a b ξ ∧ v.Fits n B C ∧
        margin ≤ 2 ^ v.j ∧ ((v.span + extra : ℕ) : ℝ) ≤ J * (Real.log (Nat.clog 2 n)) ^ 2 := by
  obtain ⟨J, hJ, span⟩ := eventual_span_log p M extra ha ha'
  refine ⟨J, hJ, ?_⟩
  filter_upwards [Design.levels p hδ T₀ M ha ha' hb hb' hξ,
      eventually_fits p M B C ha small, eventually_rounds p M ha margin, span,
      Shaving.tendsto_height.eventually_ge_atTop 2,
      (Real.tendsto_log_atTop.comp Shaving.tendsto_height).eventually_ge_atTop 1]
    with n ex fit big bound hh hl
  obtain ⟨v, ok⟩ := ex
  exact ⟨hh, hl, v, ok, fit v T₀ b ξ hb' ok,
    (big v T₀ b ξ ok).trans Nat.lt_two_pow_self.le, bound v T₀ b ξ hb' ok⟩

end Unification.OmegaNetworks.Compression.Rounds.Levels
end
