-- SPDX-License-Identifier: Apache-2.0
-- Adapted to the local network namespace and list estimates.
import Unification.OmegaNetworks.Hardness
import Unification.OmegaNetworks.FieldStage

/-!
# Tagged permutation hardness from resistance and descent

Resistance forces a lower bound on each intermediate batch cost. Iterating
the two descent bounds at a common width contradicts that lower bound.
-/

namespace Unification.OmegaNetworks.Diagonal
open Filter

/-- At every large scale and every fixed linear cost, some cheaply
realizable tensor resists simultaneous implementation for all small
powers. The permitted high-arity tables are specified by `L`. -/
def Resists (F : Type) [Field F] (L : Set (Table F)) : Prop :=
  ∀ C : ℕ, 4 ≤ C → ∃ k : ℕ, ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ w : ℕ in atTop,
    let N : ℕ := 2 ^ w
    ∃ (a : Wire) (U : Val a → Val .unit → F) (v : ℕ),
      wd a ≤ N ∧ Net F a .unit U v ∧ v ≤ N * w ^ k ∧
      ∀ d D m : ℕ, 1 ≤ d → (d : ℝ) ≤ (N : ℝ) ^ δ → D ^ 2 ≤ N →
        Wide F D L (copies a d) (copies .unit d) (power U d) m → C * N * d < m

/-- A uniform descent step along the exceptional lengths. The first
version pays a small power of the logarithm in exterior cost. The
second version allows special tables and pays constant exterior cost. -/
def Descent (F : Type) [Field F] (L : Set (Table F)) : Prop :=
  ¬Tagged.Hard F → ∃ C : ℕ, 4 ≤ C ∧ ∃ α : ℝ, 0 < α ∧ ∀ κ : ℝ, 0 < κ →
    ∃ᶠ w : ℕ in atTop,
      let N : ℕ := 2 ^ w
      ∀ (a b : Wire) (U : Val a → Val b → F) (v M : ℕ),
        Net F a b U v → v + wd a + wd b ≤ M → N ≤ M →
        (M : ℝ) ≤ (N : ℝ) ^ (21 / 20 : ℝ) →
        (∃ d m : ℕ, 1 ≤ d ∧ (d : ℝ) ≤ (N : ℝ) ^ κ ∧ PowerSize U d m ∧
          (m : ℝ) ≤ d * ((M : ℝ) * (w : ℝ) ^ (-α) + (wd a + wd b : ℕ) * (w : ℝ) ^ (α / 4))) ∧
        (∃ d D m : ℕ, 1 ≤ d ∧ (d : ℝ) ≤ (N : ℝ) ^ κ ∧ D ^ 2 ≤ N ∧
          Wide F D L (copies a d) (copies b d) (power U d) m ∧
          (m : ℝ) ≤ C * d * ((M : ℝ) * (w : ℝ) ^ (-α) + (wd a + wd b : ℕ)))

end Unification.OmegaNetworks.Diagonal

section
/-!
# Descent and tagged-permutation hardness

At each step the wide version of descent gives a lower bound on the
current per-copy cost. This absorbs the exterior cost of the trivalent
version. A fixed number of iterations then contradicts the lower bound.
-/

namespace Unification.OmegaNetworks.Diagonal
open Filter

variable {F : Type} [Field F] {L : Set (Table F)}

theorem join {x y : Wire} {U : Val x → Val y → F} {t d m D : ℕ}
    (h : Wide F D L (copies (copies x t) d) (copies (copies y t) d) (power (power U t) d) m) :
    Wide F D L (copies x (t * d)) (copies y (t * d)) (power U (t * d)) m := by
  obtain ⟨f, hf, ef⟩ := (Rewire.joinCopies x t d).inverse
  obtain ⟨g, hg, eg⟩ := (Rewire.joinCopies y t d).inverse
  have he : (fun a b => power (power U t) d (f a) (g b)) = power U (t * d) := by
    funext a b
    rw [← power_join, (ef _ a).mpr rfl, (eg _ b).mpr rfl]
  exact he ▸ (h.pre hf).post hg

private theorem large {α : ℝ} (hα : 0 < α) (k : ℕ) :
    ∀ᶠ w : ℕ in atTop, 2 ≤ w ∧ 3 ≤ (w : ℝ) ^ (α / 4) ∧
      (w : ℝ) ^ ((k : ℝ) + 1) ≤ ((2 ^ w : ℕ) : ℝ) ^ (1 / 40 : ℝ) := by
  have ht : Tendsto (fun w : ℕ => (w : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have he := isLittleO_rpow_exp_pos_mul_atTop ((k : ℝ) + 1) (by positivity : 0 < Real.log 2 / 40)
  filter_upwards [eventually_ge_atTop 2, ((tendsto_rpow_atTop (by positivity : 0 < α / 4)).comp ht).eventually_ge_atTop 3,
    ht.eventually he.eventuallyLE] with w hw hb he'
  refine ⟨hw, hb, ?_⟩
  calc
    _ ≤ Real.exp (Real.log 2 / 40 * w) := by
      simpa only [Real.norm_of_nonneg (by positivity : 0 ≤ (w : ℝ) ^ ((k : ℝ) + 1)),
        Real.norm_of_nonneg (Real.exp_nonneg _)] using he'
    _ = _ := by
      rw [Nat.cast_pow, Nat.cast_ofNat, Real.rpow_def_of_pos (by positivity), Real.log_pow]
      congr 1
      ring

private theorem absorb {w α x y : ℝ} (hw : 0 < w) (hx : 0 ≤ x)
    (hlarge : 3 ≤ w ^ (α / 4)) (hy : y ≤ x * w ^ (-α)) :
    x * w ^ (-α) + y * w ^ (α / 4) + y ≤ x * w ^ (-(α / 2)) := by
  calc
    _ ≤ x * w ^ (-α) + (x * w ^ (-α)) * w ^ (α / 4) + x * w ^ (-α) := by gcongr
    _ = x * w ^ (-α) * (2 + w ^ (α / 4)) := by ring
    _ ≤ x * w ^ (-α) * (w ^ (α / 4) * w ^ (α / 4)) := by gcongr; nlinarith
    _ = _ := by
      rw [mul_assoc, ← Real.rpow_add hw, ← Real.rpow_add hw]
      congr 2
      ring

theorem hard_of_resists (hr : Resists F L) (hd : Descent F L) : Tagged.Hard F := by
  by_contra bad
  obtain ⟨C, hC, α, hα, step⟩ := hd bad
  obtain ⟨k, δ, hδ, resist⟩ := hr (2 * C) (by omega)
  let b := α / 2
  have hb : 0 < b := half_pos hα
  obtain ⟨J, hJ⟩ := exists_nat_gt (((k : ℝ) + 1) / b)
  have hstop : (k : ℝ) + 1 < J * b := (div_lt_iff₀ hb).mp hJ
  have hJpos : 0 < (J : ℝ) := lt_trans (by positivity) hJ
  let κ := min δ (1 / 40 : ℝ) / J
  have hκ : 0 < κ := by unfold κ; positivity
  obtain ⟨w, hstep, ⟨hw, hlarge, hexp⟩, a, U, v, ha, hv, hcost, hard⟩ :=
    ((step κ hκ).and_eventually ((large hα k).and resist)).exists
  let N : ℕ := 2 ^ w
  have hw₁ : 1 < (w : ℝ) := by exact_mod_cast (by omega : 1 < w)
  have hN : 1 ≤ (N : ℝ) := by exact_mod_cast (one_le_pow₀ (by decide : 1 ≤ 2) : 1 ≤ 2 ^ w)
  have hN₀ : 0 < (N : ℝ) := zero_lt_one.trans_le hN
  have budget {j : ℕ} (hj : j ≤ J) : (j : ℝ) * κ ≤ min δ (1 / 40 : ℝ) := by
    calc
      _ ≤ (J : ℝ) * κ := by gcongr
      _ = _ := by unfold κ; field_simp
  have iterate (j : ℕ) (hj : j ≤ J) :
      ∃ t u : ℕ, 1 ≤ t ∧ (t : ℝ) ≤ (N : ℝ) ^ ((j : ℝ) * κ) ∧
        Net F (copies a t) (copies .unit t) (power U t) u ∧
        (u : ℝ) + t * (N : ℝ) ≤ t * N * (w : ℝ) ^ ((k : ℝ) + 1 - j * b) := by
    induction j with
    | zero =>
      refine ⟨1, v, le_rfl, by simp, by simpa only [one_mul] using hv.power 1, ?_⟩
      have h : v + N ≤ N * w ^ (k + 1) := by
        calc
          _ ≤ N * w ^ k + N * 1 := by rw [mul_one]; exact Nat.add_le_add_right hcost _
          _ ≤ _ := by
            rw [← mul_add, pow_succ]
            gcongr
            nlinarith [Nat.one_le_pow k w (by omega)]
      simp only [Nat.cast_one, Nat.cast_zero, one_mul, zero_mul, sub_zero,
        ← Nat.cast_add_one, Real.rpow_natCast]
      exact_mod_cast h
    | succ j ih =>
      obtain ⟨t, u, ht, ht', hnet, hu⟩ := ih (by omega)
      let M := u + t * N
      let e := wd (copies a t) + wd (copies .unit t)
      have he : e ≤ t * N := by
        simp only [e, wd_copies, wd, Nat.mul_zero, Nat.add_zero]
        exact Nat.mul_le_mul_left t ha
      have hM : (M : ℝ) ≤ t * N * (w : ℝ) ^ ((k : ℝ) + 1 - j * b) := by simpa only [M, Nat.cast_add, Nat.cast_mul]
      have ht₀ := ht'.trans (Real.rpow_le_rpow_of_exponent_le hN
        ((budget (j := j) (by omega)).trans (min_le_right _ _)))
      have hsize : (M : ℝ) ≤ (N : ℝ) ^ (21 / 20 : ℝ) := by
        calc
          _ ≤ _ := hM
          _ ≤ (N : ℝ) ^ (1 / 40 : ℝ) * N * (N : ℝ) ^ (1 / 40 : ℝ) := by
            gcongr
            exact (Real.rpow_le_rpow_of_exponent_le hw₁.le (sub_le_self _ (by positivity))).trans hexp
          _ = _ := by
            rw [show (21 / 20 : ℝ) = 1 / 40 + 1 + 1 / 40 by norm_num,
              Real.rpow_add hN₀, Real.rpow_add hN₀, Real.rpow_one]
      have copies_le {d : ℕ} (hd : (d : ℝ) ≤ (N : ℝ) ^ κ) :
          ((t * d : ℕ) : ℝ) ≤ (N : ℝ) ^ ((j.succ : ℝ) * κ) := by
        rw [Nat.cast_mul, Nat.cast_succ, add_mul, one_mul, Real.rpow_add hN₀]
        exact mul_le_mul ht' hd (by positivity) (by positivity)
      obtain ⟨htri, hwide⟩ := hstep _ _ _ _ M hnet (by omega)
        ((Nat.le_mul_of_pos_left N ht).trans (Nat.le_add_left _ _)) hsize
      have he' : (e : ℝ) ≤ t * (N : ℝ) := by exact_mod_cast he
      have hl : (t : ℝ) * N ≤ M * (w : ℝ) ^ (-α) := by
        obtain ⟨d, D, m, hd, hdk, hD, hwide, hm⟩ := hwide
        have hc := (copies_le hdk).trans
          (Real.rpow_le_rpow_of_exponent_le hN ((budget hj).trans (min_le_left _ _)))
        have hlow := hard (t * d) D m (Nat.mul_pos ht hd) hc hD (join hwide)
        have hlo : 2 * (C : ℝ) * N * (t * (d : ℝ)) < m := by exact_mod_cast hlow
        have hc' : 0 < (C : ℝ) * d := by positivity
        have h : 2 * ((t : ℝ) * N) < M * (w : ℝ) ^ (-α) + (e : ℝ) :=
          (mul_lt_mul_iff_right₀ hc').mp (by
            calc
              _ = 2 * (C : ℝ) * N * (t * (d : ℝ)) := by ring
              _ < _ := hlo.trans_le hm)
        linarith
      obtain ⟨d, m, hd, hdk, ⟨u', hnet', hm'⟩, hm⟩ := htri
      have hvm : (u' : ℝ) ≤ m := by exact_mod_cast (show u' ≤ m by omega)
      refine ⟨t * d, u', Nat.mul_pos ht hd, copies_le hdk,
        hnet'.rewire (.joinCopies a t d) (.joinCopies .unit t d) (power_join U t d), ?_⟩
      calc
        _ ≤ (d : ℝ) * (M * (w : ℝ) ^ (-α) + (e : ℝ) * (w : ℝ) ^ (α / 4)) + (t * d : ℕ) * (N : ℝ) :=
          add_le_add_left (hvm.trans hm) _
        _ ≤ (d : ℝ) * (M * (w : ℝ) ^ (-α) + ((t : ℝ) * N) * (w : ℝ) ^ (α / 4) + (t : ℝ) * N) := by
          rw [Nat.cast_mul, mul_add (d : ℝ) _ ((t : ℝ) * N), mul_comm (t : ℝ) (d : ℝ), mul_assoc]
          gcongr
        _ ≤ (d : ℝ) * (M * (w : ℝ) ^ (-b)) := mul_le_mul_of_nonneg_left
          (absorb (by linarith) (by positivity) hlarge hl) (by positivity)
        _ ≤ (d : ℝ) * ((t * N * (w : ℝ) ^ ((k : ℝ) + 1 - j * b)) * (w : ℝ) ^ (-b)) := by gcongr
        _ = _ := by
          rw [Nat.cast_mul, Nat.cast_succ, show (k : ℝ) + 1 - (j + 1) * b =
            ((k : ℝ) + 1 - j * b) + -b by ring, Real.rpow_add (by linarith : 0 < (w : ℝ))]
          ring
  obtain ⟨t, u, ht, _, _, hu⟩ := iterate J le_rfl
  have hlt : (w : ℝ) ^ ((k : ℝ) + 1 - J * b) < 1 := Real.rpow_lt_one_of_one_lt_of_neg hw₁ (by linarith)
  have := mul_lt_mul_of_pos_left hlt (by positivity : 0 < (t : ℝ) * N)
  linarith

end Unification.OmegaNetworks.Diagonal
end
