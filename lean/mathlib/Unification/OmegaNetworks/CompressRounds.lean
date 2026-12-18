-- SPDX-License-Identifier: Apache-2.0
-- Adapted to the local network namespace and list estimates.
import Unification.OmegaNetworks.CompressFunding
import Unification.OmegaNetworks.CompressScalar
import Unification.OmegaNetworks.CompressTrace

/-!
# Uniform arity reduction from bounded rounds on positive-width diagrams

The round construction may assume a suitable choice of dyadic scales, a
bound on the lengths of indices, and a nonempty diagram. The proof supplies
these conditions, treats scalar tensors separately and assembles the steps
over every field in the prescribed size window.
-/

namespace Unification.OmegaNetworks.Compression.Rounds
open Filter

namespace Levels

variable {δ a : ℝ}

theorem eventually_dictionary (p : Design δ) (M : ℕ) (ha : 0 < a) :
    ∀ᶠ n : ℕ in atTop, ∀ (v : Levels p M) (T₀ : ℕ) (b ξ : ℝ), b ≤ 1 →
      v.Suits n T₀ a b ξ → Shaving.dictionary n ≤ 2 ^ (v.box 2) := by
  obtain ⟨k, hk⟩ := exists_nat_ge (1 / a)
  have hak : 1 ≤ a * k := by rw [mul_comm]; exact (div_le_iff₀ ha).mp hk
  let c := 100 + 2 * (1 + p.gain * k) + p.growth + M * (1 + p.gain * k) + 2 * p.steps * p.groupRate
  have grow : ∀ᶠ j : ℕ in atTop, (c * j ^ 2) ^ 2 ≤ 2 ^ j := by
    have h := (isLittleO_pow_const_const_pow_of_one_lt (R := ℝ) (2 * 2)
      (by norm_num : (1 : ℝ) < 2)).const_mul_left (c ^ 2 : ℝ)
    filter_upwards [h.eventuallyLE] with j hj
    have h' : (c : ℝ) ^ 2 * (j : ℝ) ^ (2 * 2) ≤ (2 : ℝ) ^ j := (le_abs_self _).trans (by simpa using hj)
    rw [mul_pow, ← pow_mul]
    exact_mod_cast h'
  obtain ⟨j, hj⟩ := eventually_atTop.mp grow
  filter_upwards [eventually_rounds p M ha j] with n hn v T₀ b ξ hb hv
  have hcl : Nat.clog 2 (Nat.clog 2 n) ≤ v.height := Nat.clog_le_of_le_pow (by exact_mod_cast hv.2.2.1)
  have hr : v.height ≤ c * v.j ^ 2 :=
    (show v.height ≤ v.span from Nat.le_add_left ..).trans (Suits.span_square hv hb hak)
  unfold Shaving.dictionary
  apply Nat.pow_le_pow_right (by decide)
  exact (Nat.pow_le_pow_left (hcl.trans hr) 2).trans
    ((hj _ (hn v T₀ b ξ hv)).trans (Nat.pow_le_pow_right (by decide) (by omega)))

namespace Suits

variable {δ a b ξ : ℝ} {p : Design δ} {M n m T₀ : ℕ} {v : Levels p M}
  (ok : v.Suits n T₀ a b ξ)
include ok

theorem input_size (nm : n ≤ m) (upper : (m : ℝ) ≤ (n : ℝ) ^ (11 / 10 : ℝ)) : 0 < m ∧ m ≤ n ^ 2 := by
  have hn : 0 < n := by
    have hw := ok.2.1
    by_contra h
    rw [show n = 0 by omega] at hw
    norm_num at hw
  have le : (m : ℝ) ≤ (n : ℝ) ^ (2 : ℕ) := calc
    _ ≤ _ := upper
    _ ≤ (n : ℝ) ^ (2 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn) (by norm_num)
    _ = _ := Real.rpow_two _
  exact ⟨hn.trans_le nm, by exact_mod_cast le⟩

end Suits
end Levels

/-- A construction of individual rounds for diagrams with exterior bits.
The design and field window precede the choice of stage exponents.
The constants in the round budgets are independent of size and working field. -/
def BoundedRounds (F : Type) [Field F] : Prop :=
  ∀ δ β : ℝ, 0 < δ → δ ≤ 1 / 10 → 0 < β → β ≤ 1 / 2 →
    ∃ (p : Design δ) (A T₀ q C : ℕ) (L : Type) (_ : Field L) (_ : Finite L) (_ : Algebra F L),
      2 * C + 1 ≤ q ∧
      ∀ a b ξ : ℝ, 0 < a → (p.groupRate + p.groupRate * q + 1 : ℕ) * a < β →
        β ≤ b → b ≤ 1 / 2 → 0 < ξ →
      ∃ M extra margin : ℕ, ∀ J : ℝ, 0 ≤ J → ∃ (D : ℝ) (r B s : ℕ), 1 ≤ D ∧
      ∀ᶠ n : ℕ in atTop, let h := Nat.clog 2 n
        2 ≤ (h : ℝ) → 1 ≤ Real.log h → ∀ v : Levels p M, v.Suits n T₀ a b ξ →
          v.Fits n (5 * A + 2) C → margin ≤ 2 ^ v.j →
          ((v.span + extra : ℕ) : ℝ) ≤ J * (Real.log h) ^ 2 →
          ∀ (K : Type) [Field K] [Fintype K] [Algebra L K] [Algebra F K] [IsScalarTower F L K],
            A * (1 + h ^ 4) ^ A ≤ Fintype.card K → Fintype.card K ≤ h ^ (5 * A + 2) →
            ∀ (x y : Wire) (G : Diagram K x y) (m u : ℕ) (labels : Finset (Table K)),
              n ≤ m → m ≤ n ^ 2 → G.cost ≤ m → G.Respects u labels →
              labels.card ≤ 2 ^ (v.box 2) → (u : ℝ) ≤ (h : ℝ) ^ b →
              0 < wd x + wd y → Nonempty G.V →
              ((wd x + wd y : ℕ) : ℝ) ≤ m * (h : ℝ) ^ (-(2 * a)) →
              v.Trace n m a D r q B s G.eval

/-- Bounded transitions and terminal evaluators give one installation
for every eligible input, including diagrams of exterior width zero. -/
theorem BoundedRounds.installable {F : Type} [Field F] (rounds : BoundedRounds F) :
    Installable F := by
  intro δ β hd hd' hb hb'
  obtain ⟨p, A, T₀, q, C, L, _, _, _, hq, build⟩ := rounds δ β hd hd' hb hb'
  refine ⟨p, A, T₀, p.groupRate * q, L, inferInstance, inferInstance, inferInstance, ?_⟩
  intro a b ξ ha small hβ hβ' hξ
  have ha' : a ≤ 1 := by
    have h : (1 : ℝ) ≤ (p.groupRate + p.groupRate * q + 1 : ℕ) := by
      exact_mod_cast (show 1 ≤ p.groupRate + p.groupRate * q + 1 by omega)
    linarith only [mul_le_mul_of_nonneg_right h ha.le, small, hb']
  have hb₁ : b ≤ 1 := by linarith
  obtain ⟨M, extra, margin, make⟩ := build a b ξ ha small hβ hβ' hξ
  obtain ⟨J, hJ, scales⟩ := Levels.funded_levels p M (5 * A + 2) C T₀ extra margin
    (by linarith) ha ha' (hb.trans_le hβ) hb₁ hξ (p.small_exponent hq ha hb' small)
  obtain ⟨D, r, B, s, hD, run⟩ := make J hJ
  have assemble := Levels.installed_trace (p := p) (M := M) (T₀ := T₀) (b := b) (ξ := ξ)
    ha ha' hd D hD r q B s
  refine ⟨M, ?_⟩
  filter_upwards [scales, run, assemble, Levels.eventually_dictionary p M ha]
    with n scale step install dict
  obtain ⟨hh, hl, v, ok, fit, enough, span⟩ := scale
  refine ⟨v, ok, ?_⟩
  intro K _ _ _ _ _
  dsimp only
  intro lo hi x y G m u labels hm hm' size tables few arity exterior
  obtain ⟨pos, square⟩ := ok.input_size hm hm'
  by_cases edge : wd x + wd y = 0
  · exact Levels.installed_scalar ok ha hd pos edge
  have live := Nat.pos_of_ne_zero edge
  exact install v m ok K x y G.eval
    (step hh hl v ok fit enough span K lo hi x y G m u labels hm square size tables
      (few.trans (dict v T₀ b ξ hb₁ ok)) arity live (G.nonempty_of_exterior live) exterior)

/-- The bounded round construction suffices for the uniform arity step. -/
theorem BoundedRounds.uniformStage {F : Type} [Field F] (rounds : BoundedRounds F) :
    Shaving.UniformStage F :=
  rounds.installable.uniformStage

end Unification.OmegaNetworks.Compression.Rounds
