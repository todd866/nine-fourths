import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.EReal.Basic
import Mathlib.Order.LiminfLimsup
import Mathlib.Topology.Instances.EReal.Lemmas
import Mathlib.Topology.Order.LiminfLimsup
import Unification.RegistrationHeat.HorizonCollapse
import Unification.MeshBridge
import Unification.NineFourthsTime
import Unification.RecordDimension.Packing

/-!
# Uniform fatness and asymptotic record dimension `d = 3`

Replaces a hypercube with uniformly fat regions `Q_n ⊆ ℤ^(d+1)`. Under locality, thrift,
nine-fourths bridge, and eventual `T_n ≤ C r_n`, proves `d = 3`.
-/
namespace Unification.RecordDimension.Fat

open Finset Filter Topology
open Unification.RegistrationCore
open Unification.RegistrationCore.HorizonCollapse
open Unification.RecordDimension.Packing

noncomputable section

attribute [local instance 10] Classical.propDecidable

/-! ## §1. Axis-free ball evacuation and uniform fatness -/

section DiscreteCore

variable {D : ℕ}

def IsFat (β : ℝ) (Q : Finset (Fin D → ℤ)) (x₀ : Fin D → ℤ) (r : ℕ) : Prop :=
  ballFinset x₀ r ⊆ Q ∧ (Q.card : ℝ) ≤ β * ((2 * r + 1 : ℕ) : ℝ) ^ D

/-- **Uniform fatness of a family `Q_n ⊆ ℤ^D`:** a single constant `β` independent of `n`
works eventually as `n → ∞`. -/
def UniformlyFat (β : ℝ) (Q : ℕ → Finset (Fin D → ℤ))
    (x : ℕ → Fin D → ℤ) (r : ℕ → ℕ) : Prop :=
  ∀ᶠ n in atTop, IsFat β (Q n) (x n) (r n)

theorem IsFat.ball_card_le {β : ℝ} {Q : Finset (Fin D → ℤ)} {x₀ : Fin D → ℤ} {r : ℕ}
    (h : IsFat β Q x₀ r) :
    ((2 * r + 1 : ℕ) : ℝ) ^ D ≤ (Q.card : ℝ) := by
  have hc : (2 * r + 1) ^ D ≤ Q.card := by
    rw [← card_ballFinset x₀ r]
    exact Finset.card_le_card h.1
  exact_mod_cast hc

/-- Any fat region automatically forces `1 ≤ β` (in particular `0 < β`). -/
theorem IsFat.one_le_beta {β : ℝ} {Q : Finset (Fin D → ℤ)} {x₀ : Fin D → ℤ} {r : ℕ}
    (h : IsFat β Q x₀ r) : 1 ≤ β := by
  have hpos : (0 : ℝ) < ((2 * r + 1 : ℕ) : ℝ) ^ D := by positivity
  have hle : ((2 * r + 1 : ℕ) : ℝ) ^ D ≤ β * ((2 * r + 1 : ℕ) : ℝ) ^ D :=
    h.ball_card_le.trans h.2
  have h1 : (1 : ℝ) * ((2 * r + 1 : ℕ) : ℝ) ^ D ≤ β * ((2 * r + 1 : ℕ) : ℝ) ^ D := by
    simpa using hle
  exact le_of_mul_le_mul_right h1 hpos

theorem UniformlyFat.one_le_beta {β : ℝ} {Q : ℕ → Finset (Fin D → ℤ)}
    {x : ℕ → Fin D → ℤ} {r : ℕ → ℕ} (h : UniformlyFat β Q x r) : 1 ≤ β := by
  obtain ⟨n, hn⟩ := h.exists
  exact hn.one_le_beta

/-- Every hypercube `box D N` (`N ≥ 1`) is fat with constant `2^D` (and constant `1` if `N` is
odd). -/
theorem ballFinset_subset_box (D N : ℕ) (hN : 1 ≤ N) :
    ballFinset (fun _ : Fin D => (((N - 1) / 2 : ℕ) : ℤ)) ((N - 1) / 2) ⊆ box D N := by
  intro z hz
  rw [mem_ballFinset_iff] at hz
  simp only [box, Fintype.mem_piFinset, Finset.mem_Ico]
  intro j
  have hj := abs_le.mp (hz j)
  constructor <;> omega

theorem box_isFat (D N : ℕ) (hN : 1 ≤ N) :
    IsFat ((2 : ℝ) ^ D) (box D N) (fun _ : Fin D => (((N - 1) / 2 : ℕ) : ℤ)) ((N - 1) / 2) := by
  refine ⟨ballFinset_subset_box D N hN, ?_⟩
  rw [card_box]
  have hNle : N ≤ 2 * (2 * ((N - 1) / 2) + 1) := by omega
  have hpow : N ^ D ≤ 2 ^ D * (2 * ((N - 1) / 2) + 1) ^ D := by
    rw [← mul_pow]
    exact Nat.pow_le_pow_left hNle D
  exact_mod_cast hpow

theorem box_odd_isFat (D r : ℕ) :
    IsFat 1 (box D (2 * r + 1)) (fun _ : Fin D => (r : ℤ)) r := by
  refine ⟨?_, ?_⟩
  · simpa [show (2 * r + 1 - 1) / 2 = r by omega] using
      ballFinset_subset_box D (2 * r + 1) (by omega)
  · rw [card_box, one_mul]
    exact_mod_cast le_rfl

/-- **Single-scale volume-time inequality from fatness alone (no boundary-area bound, no thrift):**
`Local σ`, `Evacuates σ Q T`, and `IsFat β Q x₀ r` force `|Q| ≤ β * T^D`. -/
theorem fat_local_card_le_time_pow {β : ℝ} {σ : Equiv.Perm (Fin D → ℤ)} (hσ : Local σ)
    {Q : Finset (Fin D → ℤ)} {x₀ : Fin D → ℤ} {r T : ℕ}
    (hevac : Evacuates σ Q T) (hfat : IsFat β Q x₀ r) :
    (Q.card : ℝ) ≤ β * (T : ℝ) ^ D := by
  have hT : 2 * r + 1 ≤ T := local_evacuate_ball_time_ge hσ hfat.1 hevac
  have hTr : ((2 * r + 1 : ℕ) : ℝ) ≤ (T : ℝ) := by exact_mod_cast hT
  have hβ : 0 ≤ β := by linarith [hfat.one_le_beta]
  calc (Q.card : ℝ)
      ≤ β * ((2 * r + 1 : ℕ) : ℝ) ^ D := hfat.2
    _ ≤ β * (T : ℝ) ^ D := by gcongr

/-- **Single-scale packing from volume fatness + thrift (no boundary-area hypothesis needed):**
cancelling one factor of `T ≥ 2 * r + 1 ≥ 1` from `V * T = |Q| ≤ β * T^(d + 1)` yields
`V ≤ β * T^d`, hence `β^(-1/d) * V^(1/d) ≤ T`. -/
theorem fat_thrifty_packing_le {d r V T : ℕ} {β : ℝ} {σ : Equiv.Perm (Fin (d + 1) → ℤ)}
    (hσ : Local σ) {Q : Finset (Fin (d + 1) → ℤ)} {x₀ : Fin (d + 1) → ℤ}
    (hevac : Evacuates σ Q T) (hfat : IsFat β Q x₀ r) (hthrift : V * T = Q.card) :
    (V : ℝ) ≤ β * (T : ℝ) ^ d ∧
      (1 ≤ d → β ^ (-(1 : ℝ) / (d : ℝ)) * (V : ℝ) ^ (1 / (d : ℝ)) ≤ (T : ℝ)) := by
  have hTge : 2 * r + 1 ≤ T := local_evacuate_ball_time_ge hσ hfat.1 hevac
  have hTpos : (0 : ℝ) < (T : ℝ) := by exact_mod_cast (by omega : 0 < T)
  have hvol := fat_local_card_le_time_pow hσ hevac hfat
  have hmul : (V : ℝ) * (T : ℝ) ≤ (β * (T : ℝ) ^ d) * (T : ℝ) := by
    have hth : (V : ℝ) * (T : ℝ) = (Q.card : ℝ) := by exact_mod_cast hthrift
    rw [hth, show (β * (T : ℝ) ^ d) * (T : ℝ) = β * (T : ℝ) ^ (d + 1) by rw [pow_succ]; ring]
    exact hvol
  have hVle : (V : ℝ) ≤ β * (T : ℝ) ^ d := le_of_mul_le_mul_right hmul hTpos
  refine ⟨hVle, fun hd => ?_⟩
  have hβpos : 0 < β := by linarith [hfat.one_le_beta]
  have hdpos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (by omega)
  have hdiv : (V : ℝ) / β ≤ (T : ℝ) ^ d := (div_le_iff₀ hβpos).mpr (by linarith)
  have hpow := Real.rpow_le_rpow (div_nonneg (Nat.cast_nonneg _) hβpos.le) hdiv
    (div_nonneg zero_le_one hdpos.le)
  have hTpow : ((T : ℝ) ^ d) ^ (1 / (d : ℝ)) = (T : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg _),
      mul_one_div_cancel hdpos.ne', Real.rpow_one]
  rw [hTpow, Real.div_rpow (Nat.cast_nonneg _) hβpos.le, div_eq_mul_inv, mul_comm,
    ← Real.rpow_neg hβpos.le, show -((1 : ℝ) / (d : ℝ)) = -(1 : ℝ) / (d : ℝ) by ring] at hpow
  exact hpow

/-- **Single-scale upper time bound from an inscribed ball + fastest-up-to-`C`:**
`ballFinset x₀ r ⊆ Q` and `T ≤ C * r` (`0 ≤ C`) force `T^D ≤ C^D * |Q|`. -/
theorem inscribed_ball_time_pow_le {Q : Finset (Fin D → ℤ)} {x₀ : Fin D → ℤ} {r T : ℕ} {C : ℝ}
    (hC : 0 ≤ C) (hball : ballFinset x₀ r ⊆ Q) (hopt : (T : ℝ) ≤ C * (r : ℝ)) :
    (T : ℝ) ^ D ≤ C ^ D * (Q.card : ℝ) := by
  have hrle : (r : ℝ) ≤ ((2 * r + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : r ≤ 2 * r + 1)
  have hcard : ((2 * r + 1 : ℕ) : ℝ) ^ D ≤ (Q.card : ℝ) := by
    have : (2 * r + 1) ^ D ≤ Q.card := by
      rw [← card_ballFinset x₀ r]
      exact Finset.card_le_card hball
    exact_mod_cast this
  calc (T : ℝ) ^ D
      ≤ (C * (r : ℝ)) ^ D := pow_le_pow_left₀ (Nat.cast_nonneg T) hopt D
    _ = C ^ D * (r : ℝ) ^ D := mul_pow C (r : ℝ) D
    _ ≤ C ^ D * ((2 * r + 1 : ℕ) : ℝ) ^ D := by gcongr
    _ ≤ C ^ D * (Q.card : ℝ) := by gcongr

end DiscreteCore

/-! ## §2. Log-exponent asymptotic helpers (`Filter.Tendsto` and `Filter.liminf`) -/

section LogAsymptotics

lemma tendsto_inv_log_nat :
    Tendsto (fun n : ℕ => (Real.log (n : ℝ))⁻¹) atTop (𝓝 0) :=
  (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).inv_tendsto_atTop

lemma tendsto_const_div_log_nat (a : ℝ) :
    Tendsto (fun n : ℕ => a / Real.log (n : ℝ)) atTop (𝓝 0) := by
  simpa [div_eq_mul_inv] using (tendsto_const_nhds (x := a)).mul tendsto_inv_log_nat

lemma eventually_le_log_div_log_of_lower {f : ℕ → ℝ} {α c : ℝ} (hc : 0 < c)
    (hlo : ∀ᶠ n : ℕ in atTop, c * (n : ℝ) ^ α ≤ f n) :
    ∀ᶠ n : ℕ in atTop, α + Real.log c / Real.log (n : ℝ) ≤ Real.log (f n) / Real.log (n : ℝ) := by
  filter_upwards [eventually_ge_atTop 2, hlo] with n hn hfn
  have hn0 : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hlogn : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
  have hpos : 0 < c * (n : ℝ) ^ α := mul_pos hc (Real.rpow_pos_of_pos hn0 α)
  have hlog := Real.log_le_log hpos hfn
  rw [Real.log_mul hc.ne' (Real.rpow_pos_of_pos hn0 α).ne', Real.log_rpow hn0] at hlog
  rw [show α + Real.log c / Real.log (n : ℝ) = (Real.log c + α * Real.log (n : ℝ)) / Real.log (n : ℝ)
    by field_simp; ring]
  exact div_le_div_of_nonneg_right hlog hlogn.le

lemma eventually_log_div_log_le_of_upper {f : ℕ → ℝ} {α C : ℝ} (hC : 0 < C)
    (hpos : ∀ᶠ n : ℕ in atTop, 0 < f n)
    (hhi : ∀ᶠ n : ℕ in atTop, f n ≤ C * (n : ℝ) ^ α) :
    ∀ᶠ n : ℕ in atTop, Real.log (f n) / Real.log (n : ℝ) ≤ α + Real.log C / Real.log (n : ℝ) := by
  filter_upwards [eventually_ge_atTop 2, hpos, hhi] with n hn hfpos hfn
  have hn0 : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hlogn : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
  have hlog := Real.log_le_log hfpos hfn
  rw [Real.log_mul hC.ne' (Real.rpow_pos_of_pos hn0 α).ne', Real.log_rpow hn0] at hlog
  rw [show α + Real.log C / Real.log (n : ℝ) = (Real.log C + α * Real.log (n : ℝ)) / Real.log (n : ℝ)
    by field_simp; ring]
  exact div_le_div_of_nonneg_right hlog hlogn.le

/-- If `c * n^α ≤ f n ≤ C * n^α` eventually with `0 < c, C`, then `log (f n) / log n → α`. -/
theorem tendsto_log_div_log_of_theta {f : ℕ → ℝ} {α c C : ℝ} (hc : 0 < c) (hC : 0 < C)
    (h : ∀ᶠ n : ℕ in atTop, c * (n : ℝ) ^ α ≤ f n ∧ f n ≤ C * (n : ℝ) ^ α) :
    Tendsto (fun n : ℕ => Real.log (f n) / Real.log (n : ℝ)) atTop (𝓝 α) := by
  have hpos : ∀ᶠ n : ℕ in atTop, 0 < f n := by
    filter_upwards [eventually_ge_atTop 1, h] with n hn hfn
    have hn0 : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    exact lt_of_lt_of_le (mul_pos hc (Real.rpow_pos_of_pos hn0 α)) hfn.1
  have hlo := eventually_le_log_div_log_of_lower hc (h.mono fun _ hn => hn.1)
  have hhi := eventually_log_div_log_le_of_upper hC hpos (h.mono fun _ hn => hn.2)
  have hloT : Tendsto (fun n : ℕ => α + Real.log c / Real.log (n : ℝ)) atTop (𝓝 α) := by
    simpa using (tendsto_const_nhds (x := α)).add (tendsto_const_div_log_nat (Real.log c))
  have hhiT : Tendsto (fun n : ℕ => α + Real.log C / Real.log (n : ℝ)) atTop (𝓝 α) := by
    simpa using (tendsto_const_nhds (x := α)).add (tendsto_const_div_log_nat (Real.log C))
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hloT hhiT hlo hhi

/-- If `L n ≤ g n` eventually and `L n → α`, then `(α : EReal) ≤ liminf (g n : EReal)`. -/
theorem ereal_le_liminf_of_eventually_le {L g : ℕ → ℝ} {α : ℝ}
    (hL : Tendsto L atTop (𝓝 α)) (hle : ∀ᶠ n in atTop, L n ≤ g n) :
    (α : EReal) ≤ Filter.liminf (fun n => (g n : EReal)) atTop := by
  have hLE : Tendsto (fun n => (L n : EReal)) atTop (𝓝 (α : EReal)) :=
    (EReal.continuous_coe_iff.mpr continuous_id).tendsto α |>.comp hL
  rw [← hLE.liminf_eq]
  exact Filter.liminf_le_liminf (hle.mono fun _ h => EReal.coe_le_coe_iff.mpr h)

/-- If `L n ≤ g n` eventually and `L n → α`, then for every `ε > 0`, eventually `α - ε ≤ g n`. -/
theorem eventually_sub_le_of_tendsto_le {L g : ℕ → ℝ} {α : ℝ}
    (hL : Tendsto L atTop (𝓝 α)) (hle : ∀ᶠ n in atTop, L n ≤ g n) :
    ∀ ε > 0, ∀ᶠ n in atTop, α - ε ≤ g n := by
  intro ε hε
  have hEv : ∀ᶠ n in atTop, α - ε < L n :=
    hL.eventually (Ioi_mem_nhds (by linarith))
  filter_upwards [hEv, hle] with n h1 h2
  linarith

end LogAsymptotics

/-! ## §3. Uniform Fatness ⇒ `d ≥ 3`, and (+ fastest up to `C`) ⇒ `d = 3` -/

section MainTheorems

/-- **THEOREM 1a (General exact exponent lower bound from uniform fatness alone — no thrift):**
for a uniformly fat family `Q_n ⊆ ℤ^(d + 1)` evacuated by local exchanges `σ_n` in `T_n` steps
with `|Q_n| ≥ c_W * n^m` eventually (`c_W > 0`):
1. `1 ≤ β`,
2. eventually `m / (d + 1) + (log c_W - log β) / ((d + 1) * log n) ≤ log T_n / log n`,
3. for every `ε > 0`, eventually `m / (d + 1) - ε ≤ log T_n / log n`,
4. `liminf_{n → ∞} (log T_n / log n) ≥ m / (d + 1)` (in `EReal`, with no upper bound on `T_n`),
5. for any real limit `γ` of `log T_n / log n`, `m / (d + 1) ≤ γ`. -/
theorem fat_local_time_liminf {d : ℕ} {β cW m : ℝ} (hcW : 0 < cW)
    {Q : ℕ → Finset (Fin (d + 1) → ℤ)} {σ : ℕ → Equiv.Perm (Fin (d + 1) → ℤ)}
    {T : ℕ → ℕ} {x : ℕ → Fin (d + 1) → ℤ} {r : ℕ → ℕ}
    (hloc : ∀ᶠ n in atTop, Local (σ n))
    (hevac : ∀ᶠ n in atTop, Evacuates (σ n) (Q n) (T n))
    (hfat : UniformlyFat β Q x r)
    (hWlo : ∀ᶠ n : ℕ in atTop, cW * (n : ℝ) ^ m ≤ ((Q n).card : ℝ)) :
    1 ≤ β ∧
      (∀ᶠ n : ℕ in atTop,
        m / ((d : ℝ) + 1) + (Real.log cW - Real.log β) / (((d : ℝ) + 1) * Real.log (n : ℝ)) ≤
          Real.log (T n : ℝ) / Real.log (n : ℝ)) ∧
      (∀ ε > 0, ∀ᶠ n : ℕ in atTop, m / ((d : ℝ) + 1) - ε ≤ Real.log (T n : ℝ) / Real.log (n : ℝ)) ∧
      (((m / ((d : ℝ) + 1) : ℝ) : EReal) ≤
        Filter.liminf (fun n : ℕ => ((Real.log (T n : ℝ) / Real.log (n : ℝ) : ℝ) : EReal)) atTop) ∧
      (∀ γ : ℝ, Tendsto (fun n : ℕ => Real.log (T n : ℝ) / Real.log (n : ℝ)) atTop (𝓝 γ) →
        m / ((d : ℝ) + 1) ≤ γ) := by
  have hβ1 : 1 ≤ β := hfat.one_le_beta
  have hβpos : 0 < β := by linarith
  have hd1pos : (0 : ℝ) < (d : ℝ) + 1 := by positivity
  have hEvBound : ∀ᶠ n : ℕ in atTop,
      m / ((d : ℝ) + 1) + (Real.log cW - Real.log β) / (((d : ℝ) + 1) * Real.log (n : ℝ)) ≤
        Real.log (T n : ℝ) / Real.log (n : ℝ) := by
    filter_upwards [eventually_ge_atTop 2, hloc, hevac, hfat, hWlo] with n hn hln hen hfn hWn
    have hn0 : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    have hlogn : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
    have hTge : 2 * r n + 1 ≤ T n := local_evacuate_ball_time_ge hln hfn.1 hen
    have hTpos : (0 : ℝ) < (T n : ℝ) := by exact_mod_cast (by omega : 0 < T n)
    have hvol : cW * (n : ℝ) ^ m ≤ β * (T n : ℝ) ^ (d + 1) :=
      hWn.trans (fat_local_card_le_time_pow hln hen hfn)
    have hposL : 0 < cW * (n : ℝ) ^ m := mul_pos hcW (Real.rpow_pos_of_pos hn0 m)
    have hlog := Real.log_le_log hposL hvol
    rw [Real.log_mul hcW.ne' (Real.rpow_pos_of_pos hn0 m).ne', Real.log_rpow hn0,
      Real.log_mul hβpos.ne' (pow_pos hTpos (d + 1)).ne', Real.log_pow] at hlog
    push_cast at hlog
    have hdiv : (Real.log cW - Real.log β + m * Real.log (n : ℝ)) / (((d : ℝ) + 1) * Real.log (n : ℝ)) ≤
        Real.log (T n : ℝ) / Real.log (n : ℝ) := by
      rw [div_le_div_iff₀ (mul_pos hd1pos hlogn) hlogn]
      nlinarith
    have hrew : m / ((d : ℝ) + 1) +
        (Real.log cW - Real.log β) / (((d : ℝ) + 1) * Real.log (n : ℝ)) =
        (Real.log cW - Real.log β + m * Real.log (n : ℝ)) /
          (((d : ℝ) + 1) * Real.log (n : ℝ)) := by
      field_simp [hd1pos.ne', hlogn.ne']
      ring
    rwa [hrew]
  have hLTend : Tendsto (fun n : ℕ =>
      m / ((d : ℝ) + 1) + (Real.log cW - Real.log β) / (((d : ℝ) + 1) * Real.log (n : ℝ)))
      atTop (𝓝 (m / ((d : ℝ) + 1))) := by
    have h0 : Tendsto (fun n : ℕ =>
        ((Real.log cW - Real.log β) / ((d : ℝ) + 1)) / Real.log (n : ℝ)) atTop (𝓝 0) :=
      tendsto_const_div_log_nat _
    have hEq : (fun n : ℕ =>
        m / ((d : ℝ) + 1) + (Real.log cW - Real.log β) / (((d : ℝ) + 1) * Real.log (n : ℝ))) =
        (fun n : ℕ =>
          m / ((d : ℝ) + 1) + ((Real.log cW - Real.log β) / ((d : ℝ) + 1)) / Real.log (n : ℝ)) := by
      funext n; rw [div_div]
    rw [hEq]
    simpa using (tendsto_const_nhds (x := m / ((d : ℝ) + 1))).add h0
  exact ⟨hβ1, hEvBound, eventually_sub_le_of_tendsto_le hLTend hEvBound,
    ereal_le_liminf_of_eventually_le hLTend hEvBound,
    fun γ hγ => le_of_tendsto_of_tendsto hLTend hγ hEvBound⟩

/-- From thrift `V_n * T_n = |Q_n|`, `|Q_n| ≍ n^m`, and `V_n ≍ n^w`, deduce the exact limits
`log |Q_n| / log n → m`, `log V_n / log n → w`, and `log T_n / log n → m - w`. -/
theorem thrifty_theta_time_tendsto {D : ℕ} {cW CW cV CV m w : ℝ}
    (hcW : 0 < cW) (hCW : 0 < CW) (hcV : 0 < cV) (hCV : 0 < CV)
    {Q : ℕ → Finset (Fin D → ℤ)} {V T : ℕ → ℕ}
    (hthrift : ∀ᶠ n in atTop, V n * T n = (Q n).card)
    (hW : ∀ᶠ n : ℕ in atTop, cW * (n : ℝ) ^ m ≤ ((Q n).card : ℝ) ∧ ((Q n).card : ℝ) ≤ CW * (n : ℝ) ^ m)
    (hV : ∀ᶠ n : ℕ in atTop, cV * (n : ℝ) ^ w ≤ (V n : ℝ) ∧ (V n : ℝ) ≤ CV * (n : ℝ) ^ w) :
    Tendsto (fun n : ℕ => Real.log ((Q n).card : ℝ) / Real.log (n : ℝ)) atTop (𝓝 m) ∧
      Tendsto (fun n : ℕ => Real.log (V n : ℝ) / Real.log (n : ℝ)) atTop (𝓝 w) ∧
      Tendsto (fun n : ℕ => Real.log (T n : ℝ) / Real.log (n : ℝ)) atTop (𝓝 (m - w)) := by
  have hTtheta : ∀ᶠ n : ℕ in atTop,
      (cW / CV) * (n : ℝ) ^ (m - w) ≤ (T n : ℝ) ∧ (T n : ℝ) ≤ (CW / cV) * (n : ℝ) ^ (m - w) := by
    filter_upwards [eventually_ge_atTop 1, hthrift, hW, hV] with n hn hth hWn hVn
    have hn0 : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    have hVpos : (0 : ℝ) < (V n : ℝ) :=
      lt_of_lt_of_le (mul_pos hcV (Real.rpow_pos_of_pos hn0 w)) hVn.1
    have hTeq : (T n : ℝ) = ((Q n).card : ℝ) / (V n : ℝ) := by
      have hmul : (V n : ℝ) * (T n : ℝ) = ((Q n).card : ℝ) := by exact_mod_cast hth
      exact (eq_div_iff hVpos.ne').mpr (by linarith)
    rw [hTeq, Real.rpow_sub hn0]
    constructor
    · rw [div_mul_div_comm, div_le_div_iff₀ (mul_pos hCV (Real.rpow_pos_of_pos hn0 w)) hVpos]
      calc cW * (n : ℝ) ^ m * (V n : ℝ)
          ≤ ((Q n).card : ℝ) * (V n : ℝ) := by gcongr; exact hWn.1
        _ ≤ ((Q n).card : ℝ) * (CV * (n : ℝ) ^ w) := by gcongr; exact hVn.2
    · rw [div_mul_div_comm, div_le_div_iff₀ hVpos (mul_pos hcV (Real.rpow_pos_of_pos hn0 w))]
      calc ((Q n).card : ℝ) * (cV * (n : ℝ) ^ w)
          ≤ (CW * (n : ℝ) ^ m) * (cV * (n : ℝ) ^ w) := by gcongr; exact hWn.2
        _ ≤ (CW * (n : ℝ) ^ m) * (V n : ℝ) := by gcongr; exact hVn.1
  exact ⟨tendsto_log_div_log_of_theta hcW hCW hW,
    tendsto_log_div_log_of_theta hcV hCV hV,
    tendsto_log_div_log_of_theta (div_pos hcW hCV) (div_pos hCW hcV) hTtheta⟩

/-- **THEOREM 1b (General `(m, w)` dimension lower bound from uniform fatness + thrift):**
for `w < m`, `m / (d + 1) ≤ m - w`, equivalently `w / (m - w) ≤ d`. -/
theorem fat_thrifty_dim_ge {d : ℕ} {β cW CW cV CV m w : ℝ}
    (hcW : 0 < cW) (hCW : 0 < CW) (hcV : 0 < cV) (hCV : 0 < CV) (hwm : w < m)
    {Q : ℕ → Finset (Fin (d + 1) → ℤ)} {σ : ℕ → Equiv.Perm (Fin (d + 1) → ℤ)}
    {V T : ℕ → ℕ} {x : ℕ → Fin (d + 1) → ℤ} {r : ℕ → ℕ}
    (hloc : ∀ᶠ n in atTop, Local (σ n))
    (hevac : ∀ᶠ n in atTop, Evacuates (σ n) (Q n) (T n))
    (hfat : UniformlyFat β Q x r)
    (hthrift : ∀ᶠ n in atTop, V n * T n = (Q n).card)
    (hW : ∀ᶠ n : ℕ in atTop, cW * (n : ℝ) ^ m ≤ ((Q n).card : ℝ) ∧ ((Q n).card : ℝ) ≤ CW * (n : ℝ) ^ m)
    (hV : ∀ᶠ n : ℕ in atTop, cV * (n : ℝ) ^ w ≤ (V n : ℝ) ∧ (V n : ℝ) ≤ CV * (n : ℝ) ^ w) :
    Tendsto (fun n : ℕ => Real.log (T n : ℝ) / Real.log (n : ℝ)) atTop (𝓝 (m - w)) ∧
      m / ((d : ℝ) + 1) ≤ m - w ∧
      w / (m - w) ≤ (d : ℝ) := by
  have hlim := fat_local_time_liminf hcW hloc hevac hfat (hW.mono fun _ h => h.1)
  have hth := thrifty_theta_time_tendsto hcW hCW hcV hCV hthrift hW hV
  have hle : m / ((d : ℝ) + 1) ≤ m - w := hlim.2.2.2.2 (m - w) hth.2.2
  have hd1pos : (0 : ℝ) < (d : ℝ) + 1 := by positivity
  have hmwpos : 0 < m - w := by linarith
  have hmul : m ≤ (m - w) * ((d : ℝ) + 1) := (div_le_iff₀ hd1pos).mp hle
  have hdge : w / (m - w) ≤ (d : ℝ) := (div_le_iff₀ hmwpos).mpr (by nlinarith)
  exact ⟨hth.2.2, hle, hdge⟩

/-- **THEOREM 1 (Main `(3, 9/4)` lower bound — `3 ≤ d` from uniform fatness alone, NO cube):**
for any family of local exchanges `σ_n` evacuating finite regions `Q_n ⊆ ℤ^(d + 1)` in `T_n` steps,
with exact thrift `V_n * T_n = |Q_n|`, `|Q_n| ≍ n^3`, `V_n ≍ n^(9/4)`, and uniform fatness
`|Q_n| ≤ β * (2 * r_n + 1)^(d + 1)`:
1. `log |Q_n| / log n → 3`, `log V_n / log n → 9/4`, `log T_n / log n → 3/4`,
2. `liminf (log T_n / log n) ≥ 3 / (d + 1)` (both in `EReal` and in `ℝ`),
3. **`3 ≤ d`** (for every `d : ℕ`, with no axis, no box shape, and no boundary-area bound). -/
theorem nine_fourths_fat_dim_ge_three {d : ℕ} {β cW CW cV CV : ℝ}
    (hcW : 0 < cW) (hCW : 0 < CW) (hcV : 0 < cV) (hCV : 0 < CV)
    {Q : ℕ → Finset (Fin (d + 1) → ℤ)} {σ : ℕ → Equiv.Perm (Fin (d + 1) → ℤ)}
    {V T : ℕ → ℕ} {x : ℕ → Fin (d + 1) → ℤ} {r : ℕ → ℕ}
    (hloc : ∀ᶠ n in atTop, Local (σ n))
    (hevac : ∀ᶠ n in atTop, Evacuates (σ n) (Q n) (T n))
    (hfat : UniformlyFat β Q x r)
    (hthrift : ∀ᶠ n in atTop, V n * T n = (Q n).card)
    (hW : ∀ᶠ n : ℕ in atTop, cW * (n : ℝ) ^ (3 : ℝ) ≤ ((Q n).card : ℝ) ∧
      ((Q n).card : ℝ) ≤ CW * (n : ℝ) ^ (3 : ℝ))
    (hV : ∀ᶠ n : ℕ in atTop, cV * (n : ℝ) ^ ((9 : ℝ) / 4) ≤ (V n : ℝ) ∧
      (V n : ℝ) ≤ CV * (n : ℝ) ^ ((9 : ℝ) / 4)) :
    Tendsto (fun n : ℕ => Real.log ((Q n).card : ℝ) / Real.log (n : ℝ)) atTop (𝓝 (3 : ℝ)) ∧
      Tendsto (fun n : ℕ => Real.log (V n : ℝ) / Real.log (n : ℝ)) atTop (𝓝 ((9 : ℝ) / 4)) ∧
      Tendsto (fun n : ℕ => Real.log (T n : ℝ) / Real.log (n : ℝ)) atTop (𝓝 ((3 : ℝ) / 4)) ∧
      ((((3 : ℝ) / ((d : ℝ) + 1) : ℝ) : EReal) ≤
        Filter.liminf (fun n : ℕ => ((Real.log (T n : ℝ) / Real.log (n : ℝ) : ℝ) : EReal)) atTop) ∧
      ((3 : ℝ) / ((d : ℝ) + 1) ≤
        Filter.liminf (fun n : ℕ => Real.log (T n : ℝ) / Real.log (n : ℝ)) atTop) ∧
      3 ≤ d := by
  have hlim := fat_local_time_liminf hcW hloc hevac hfat (hW.mono fun _ h => h.1)
  have hth := thrifty_theta_time_tendsto hcW hCW hcV hCV hthrift hW hV
  have hT34 : Tendsto (fun n : ℕ => Real.log (T n : ℝ) / Real.log (n : ℝ)) atTop (𝓝 ((3 : ℝ) / 4)) := by
    simpa [show (3 : ℝ) - 9 / 4 = 3 / 4 by norm_num] using hth.2.2
  have hle : (3 : ℝ) / ((d : ℝ) + 1) ≤ 3 / 4 := hlim.2.2.2.2 (3 / 4) hT34
  have hliminfR : (3 : ℝ) / ((d : ℝ) + 1) ≤
      Filter.liminf (fun n : ℕ => Real.log (T n : ℝ) / Real.log (n : ℝ)) atTop := by
    rw [hT34.liminf_eq]
    exact hle
  have hd3R : (3 : ℝ) ≤ (d : ℝ) := by
    have hd1pos : (0 : ℝ) < (d : ℝ) + 1 := by positivity
    have hmul : (3 : ℝ) ≤ (3 / 4) * ((d : ℝ) + 1) := (div_le_iff₀ hd1pos).mp hle
    linarith
  exact ⟨hth.1, hth.2.1, hT34, hlim.2.2.2.1, hliminfR, by exact_mod_cast hd3R⟩

/-- **Corollary (Asymptotic packing exponent from volume fatness + thrift):**
cancelling `T_n` from `V_n * T_n = |Q_n| ≤ β * T_n^(d + 1)` also gives `V_n ≤ β * T_n^d`
eventually, hence `log T_n / log V_n → 1 / 3` and `1 / d ≤ 1 / 3` (equivalently `9 / (4d) ≤ 3/4`). -/
theorem nine_fourths_fat_packing_exponent {d : ℕ} {β cW CW cV CV : ℝ}
    (hcW : 0 < cW) (hCW : 0 < CW) (hcV : 0 < cV) (hCV : 0 < CV)
    {Q : ℕ → Finset (Fin (d + 1) → ℤ)} {σ : ℕ → Equiv.Perm (Fin (d + 1) → ℤ)}
    {V T : ℕ → ℕ} {x : ℕ → Fin (d + 1) → ℤ} {r : ℕ → ℕ}
    (hloc : ∀ᶠ n in atTop, Local (σ n))
    (hevac : ∀ᶠ n in atTop, Evacuates (σ n) (Q n) (T n))
    (hfat : UniformlyFat β Q x r)
    (hthrift : ∀ᶠ n in atTop, V n * T n = (Q n).card)
    (hW : ∀ᶠ n : ℕ in atTop, cW * (n : ℝ) ^ (3 : ℝ) ≤ ((Q n).card : ℝ) ∧
      ((Q n).card : ℝ) ≤ CW * (n : ℝ) ^ (3 : ℝ))
    (hV : ∀ᶠ n : ℕ in atTop, cV * (n : ℝ) ^ ((9 : ℝ) / 4) ≤ (V n : ℝ) ∧
      (V n : ℝ) ≤ CV * (n : ℝ) ^ ((9 : ℝ) / 4)) :
    (∀ᶠ n : ℕ in atTop, (V n : ℝ) ≤ β * (T n : ℝ) ^ d) ∧
      Tendsto (fun n : ℕ => Real.log (T n : ℝ) / Real.log (V n : ℝ)) atTop (𝓝 ((1 : ℝ) / 3)) ∧
      (1 : ℝ) / (d : ℝ) ≤ 1 / 3 := by
  have hmain := nine_fourths_fat_dim_ge_three hcW hCW hcV hCV hloc hevac hfat hthrift hW hV
  have hpack : ∀ᶠ n : ℕ in atTop, (V n : ℝ) ≤ β * (T n : ℝ) ^ d := by
    filter_upwards [hloc, hevac, hfat, hthrift] with n hln hen hfn hth
    exact (fat_thrifty_packing_le hln hen hfn hth).1
  have hdiv : Tendsto (fun n : ℕ =>
      (Real.log (T n : ℝ) / Real.log (n : ℝ)) / (Real.log (V n : ℝ) / Real.log (n : ℝ)))
      atTop (𝓝 (((3 : ℝ) / 4) / ((9 : ℝ) / 4))) :=
    hmain.2.2.1.div hmain.2.1 (by norm_num)
  have hratio : Tendsto (fun n : ℕ => Real.log (T n : ℝ) / Real.log (V n : ℝ))
      atTop (𝓝 ((1 : ℝ) / 3)) := by
    have hEq : (fun n : ℕ =>
        (Real.log (T n : ℝ) / Real.log (n : ℝ)) / (Real.log (V n : ℝ) / Real.log (n : ℝ))) =ᶠ[atTop]
        (fun n : ℕ => Real.log (T n : ℝ) / Real.log (V n : ℝ)) := by
      filter_upwards [eventually_ge_atTop 2] with n hn
      have hlogn : Real.log (n : ℝ) ≠ 0 :=
        (Real.log_pos (by exact_mod_cast (by omega : 1 < n))).ne'
      exact div_div_div_cancel_right₀ hlogn _ _
    have hnorm : ((3 : ℝ) / 4) / ((9 : ℝ) / 4) = 1 / 3 := by norm_num
    rw [hnorm] at hdiv
    exact hdiv.congr' hEq
  have hd3 : (3 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hmain.2.2.2.2.2
  have hinv : (1 : ℝ) / (d : ℝ) ≤ 1 / 3 :=
    one_div_le_one_div_of_le (by norm_num) hd3
  exact ⟨hpack, hratio, hinv⟩

/-- **THEOREM 2a (Exact time exponent `m / (d + 1)` when fastest up to a constant `T_n ≤ C * r_n`):**
adding `T_n ≤ C * r_n` (eventually) to uniform fatness and `|Q_n| ≍ n^m` squeezes
`log T_n / log n → m / (d + 1)` (deriving `0 < C` automatically). -/
theorem fat_optimal_time_tendsto {d : ℕ} {β cW CW C m : ℝ} (hcW : 0 < cW) (hCW : 0 < CW)
    {Q : ℕ → Finset (Fin (d + 1) → ℤ)} {σ : ℕ → Equiv.Perm (Fin (d + 1) → ℤ)}
    {T : ℕ → ℕ} {x : ℕ → Fin (d + 1) → ℤ} {r : ℕ → ℕ}
    (hloc : ∀ᶠ n in atTop, Local (σ n))
    (hevac : ∀ᶠ n in atTop, Evacuates (σ n) (Q n) (T n))
    (hfat : UniformlyFat β Q x r)
    (hW : ∀ᶠ n : ℕ in atTop, cW * (n : ℝ) ^ m ≤ ((Q n).card : ℝ) ∧ ((Q n).card : ℝ) ≤ CW * (n : ℝ) ^ m)
    (hopt : ∀ᶠ n : ℕ in atTop, (T n : ℝ) ≤ C * (r n : ℝ)) :
    0 < C ∧
      Tendsto (fun n : ℕ => Real.log (T n : ℝ) / Real.log (n : ℝ))
        atTop (𝓝 (m / ((d : ℝ) + 1))) := by
  have hCpos : 0 < C := by
    obtain ⟨n, hln, hen, hfn, hon⟩ := (hloc.and (hevac.and (hfat.and hopt))).exists
    have hTge : 2 * r n + 1 ≤ T n := local_evacuate_ball_time_ge hln hfn.1 hen
    have h1 : (1 : ℝ) ≤ C * (r n : ℝ) := by
      have : (1 : ℝ) ≤ (T n : ℝ) := by exact_mod_cast (by omega : 1 ≤ T n)
      linarith
    have hrnn : (0 : ℝ) ≤ (r n : ℝ) := Nat.cast_nonneg _
    by_contra hle
    have hC0 : C ≤ 0 := not_lt.mp hle
    have : C * (r n : ℝ) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hC0 hrnn
    linarith
  have hd1pos : (0 : ℝ) < (d : ℝ) + 1 := by positivity
  have hlo := fat_local_time_liminf hcW hloc hevac hfat (hW.mono fun _ h => h.1)
  have hhiEv : ∀ᶠ n : ℕ in atTop,
      Real.log (T n : ℝ) / Real.log (n : ℝ) ≤
        m / ((d : ℝ) + 1) +
          (Real.log (C ^ (d + 1) * CW)) / (((d : ℝ) + 1) * Real.log (n : ℝ)) := by
    filter_upwards [eventually_ge_atTop 2, hloc, hevac, hfat, hW, hopt] with n hn hln hen hfn hWn hon
    have hn0 : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    have hlogn : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
    have hTge : 2 * r n + 1 ≤ T n := local_evacuate_ball_time_ge hln hfn.1 hen
    have hTpos : (0 : ℝ) < (T n : ℝ) := by exact_mod_cast (by omega : 0 < T n)
    have hTpow : (T n : ℝ) ^ (d + 1) ≤ (C ^ (d + 1) * CW) * (n : ℝ) ^ m := by
      calc (T n : ℝ) ^ (d + 1)
          ≤ C ^ (d + 1) * ((Q n).card : ℝ) := inscribed_ball_time_pow_le hCpos.le hfn.1 hon
        _ ≤ C ^ (d + 1) * (CW * (n : ℝ) ^ m) := by gcongr; exact hWn.2
        _ = (C ^ (d + 1) * CW) * (n : ℝ) ^ m := by ring
    have hKpos : 0 < C ^ (d + 1) * CW := mul_pos (pow_pos hCpos (d + 1)) hCW
    have hlog := Real.log_le_log (pow_pos hTpos (d + 1)) hTpow
    rw [Real.log_pow, Real.log_mul hKpos.ne' (Real.rpow_pos_of_pos hn0 m).ne',
      Real.log_rpow hn0] at hlog
    push_cast at hlog
    have hdiv : Real.log (T n : ℝ) / Real.log (n : ℝ) ≤
        (Real.log (C ^ (d + 1) * CW) + m * Real.log (n : ℝ)) /
          (((d : ℝ) + 1) * Real.log (n : ℝ)) := by
      rw [div_le_div_iff₀ hlogn (mul_pos hd1pos hlogn)]
      nlinarith
    have hrew : m / ((d : ℝ) + 1) +
        Real.log (C ^ (d + 1) * CW) / (((d : ℝ) + 1) * Real.log (n : ℝ)) =
        (Real.log (C ^ (d + 1) * CW) + m * Real.log (n : ℝ)) /
          (((d : ℝ) + 1) * Real.log (n : ℝ)) := by
      field_simp [hd1pos.ne', hlogn.ne']
      ring
    rwa [hrew]
  have hloT : Tendsto (fun n : ℕ =>
      m / ((d : ℝ) + 1) + (Real.log cW - Real.log β) / (((d : ℝ) + 1) * Real.log (n : ℝ)))
      atTop (𝓝 (m / ((d : ℝ) + 1))) := by
    have hEq : (fun n : ℕ =>
        m / ((d : ℝ) + 1) + (Real.log cW - Real.log β) / (((d : ℝ) + 1) * Real.log (n : ℝ))) =
        (fun n : ℕ =>
          m / ((d : ℝ) + 1) + ((Real.log cW - Real.log β) / ((d : ℝ) + 1)) / Real.log (n : ℝ)) := by
      funext n; rw [div_div]
    rw [hEq]
    simpa using (tendsto_const_nhds (x := m / ((d : ℝ) + 1))).add (tendsto_const_div_log_nat _)
  have hhiT : Tendsto (fun n : ℕ =>
      m / ((d : ℝ) + 1) + Real.log (C ^ (d + 1) * CW) / (((d : ℝ) + 1) * Real.log (n : ℝ)))
      atTop (𝓝 (m / ((d : ℝ) + 1))) := by
    have hEq : (fun n : ℕ =>
        m / ((d : ℝ) + 1) + Real.log (C ^ (d + 1) * CW) / (((d : ℝ) + 1) * Real.log (n : ℝ))) =
        (fun n : ℕ =>
          m / ((d : ℝ) + 1) + (Real.log (C ^ (d + 1) * CW) / ((d : ℝ) + 1)) / Real.log (n : ℝ)) := by
      funext n; rw [div_div]
    rw [hEq]
    simpa using (tendsto_const_nhds (x := m / ((d : ℝ) + 1))).add (tendsto_const_div_log_nat _)
  exact ⟨hCpos, tendsto_of_tendsto_of_tendsto_of_le_of_le' hloT hhiT hlo.2.1 hhiEv⟩

/-- **THEOREM 2b (General `(m, w)` exact dimension `d = w / (m - w)`):**
under uniform fatness + thrift + fastest-up-to-`C`, `(d : ℝ) = w / (m - w)`. -/
theorem fat_optimal_dim_eq {d : ℕ} {β cW CW cV CV C m w : ℝ}
    (hcW : 0 < cW) (hCW : 0 < CW) (hcV : 0 < cV) (hCV : 0 < CV) (hwm : w < m)
    {Q : ℕ → Finset (Fin (d + 1) → ℤ)} {σ : ℕ → Equiv.Perm (Fin (d + 1) → ℤ)}
    {V T : ℕ → ℕ} {x : ℕ → Fin (d + 1) → ℤ} {r : ℕ → ℕ}
    (hloc : ∀ᶠ n in atTop, Local (σ n))
    (hevac : ∀ᶠ n in atTop, Evacuates (σ n) (Q n) (T n))
    (hfat : UniformlyFat β Q x r)
    (hthrift : ∀ᶠ n in atTop, V n * T n = (Q n).card)
    (hW : ∀ᶠ n : ℕ in atTop, cW * (n : ℝ) ^ m ≤ ((Q n).card : ℝ) ∧ ((Q n).card : ℝ) ≤ CW * (n : ℝ) ^ m)
    (hV : ∀ᶠ n : ℕ in atTop, cV * (n : ℝ) ^ w ≤ (V n : ℝ) ∧ (V n : ℝ) ≤ CV * (n : ℝ) ^ w)
    (hopt : ∀ᶠ n : ℕ in atTop, (T n : ℝ) ≤ C * (r n : ℝ)) :
    Tendsto (fun n : ℕ => Real.log (T n : ℝ) / Real.log (n : ℝ)) atTop (𝓝 (m / ((d : ℝ) + 1))) ∧
      Tendsto (fun n : ℕ => Real.log (T n : ℝ) / Real.log (n : ℝ)) atTop (𝓝 (m - w)) ∧
      (d : ℝ) = w / (m - w) := by
  have h1 := (fat_optimal_time_tendsto hcW hCW hloc hevac hfat hW hopt).2
  have h2 := (thrifty_theta_time_tendsto hcW hCW hcV hCV hthrift hW hV).2.2
  have heq : m / ((d : ℝ) + 1) = m - w := tendsto_nhds_unique h1 h2
  have hd1pos : (0 : ℝ) < (d : ℝ) + 1 := by positivity
  have hmwpos : 0 < m - w := by linarith
  have hmul : m = (m - w) * ((d : ℝ) + 1) := (div_eq_iff hd1pos.ne').mp heq
  have hd : (d : ℝ) = w / (m - w) := by
    rw [eq_div_iff hmwpos.ne']
    nlinarith
  exact ⟨h1, h2, hd⟩

/-- **THEOREM 2 (Main `(3, 9/4)` exact dimension — `d = 3` from uniform fatness + fastest up to `C`):**
adding `T_n ≤ C * r_n` (eventually) to `nine_fourths_fat_dim_ge_three` pins down
`log T_n / log n → 3 / (d + 1) = 3 / 4`, hence **`d = 3`**, with no cube or box assumption. -/
theorem nine_fourths_fat_dim_eq_three {d : ℕ} {β cW CW cV CV C : ℝ}
    (hcW : 0 < cW) (hCW : 0 < CW) (hcV : 0 < cV) (hCV : 0 < CV)
    {Q : ℕ → Finset (Fin (d + 1) → ℤ)} {σ : ℕ → Equiv.Perm (Fin (d + 1) → ℤ)}
    {V T : ℕ → ℕ} {x : ℕ → Fin (d + 1) → ℤ} {r : ℕ → ℕ}
    (hloc : ∀ᶠ n in atTop, Local (σ n))
    (hevac : ∀ᶠ n in atTop, Evacuates (σ n) (Q n) (T n))
    (hfat : UniformlyFat β Q x r)
    (hthrift : ∀ᶠ n in atTop, V n * T n = (Q n).card)
    (hW : ∀ᶠ n : ℕ in atTop, cW * (n : ℝ) ^ (3 : ℝ) ≤ ((Q n).card : ℝ) ∧
      ((Q n).card : ℝ) ≤ CW * (n : ℝ) ^ (3 : ℝ))
    (hV : ∀ᶠ n : ℕ in atTop, cV * (n : ℝ) ^ ((9 : ℝ) / 4) ≤ (V n : ℝ) ∧
      (V n : ℝ) ≤ CV * (n : ℝ) ^ ((9 : ℝ) / 4))
    (hopt : ∀ᶠ n : ℕ in atTop, (T n : ℝ) ≤ C * (r n : ℝ)) :
    Tendsto (fun n : ℕ => Real.log (T n : ℝ) / Real.log (n : ℝ))
        atTop (𝓝 ((3 : ℝ) / ((d : ℝ) + 1))) ∧
      Tendsto (fun n : ℕ => Real.log (T n : ℝ) / Real.log (n : ℝ)) atTop (𝓝 ((3 : ℝ) / 4)) ∧
      d = 3 := by
  have h := fat_optimal_dim_eq hcW hCW hcV hCV (by norm_num : ((9 : ℝ) / 4) < 3)
    hloc hevac hfat hthrift hW hV hopt
  have hT34 : Tendsto (fun n : ℕ => Real.log (T n : ℝ) / Real.log (n : ℝ))
      atTop (𝓝 ((3 : ℝ) / 4)) := by
    simpa [show (3 : ℝ) - 9 / 4 = 3 / 4 by norm_num] using h.2.1
  have hdR : (d : ℝ) = 3 := by
    have := h.2.2
    norm_num at this
    exact this
  exact ⟨h.1, hT34, by exact_mod_cast hdR⟩

end MainTheorems

/-! ## §4. Cylinders & Fat Non-Box Family Witness (`lShapeFamily`, strictly weaker than cubes) -/

section NonBoxWitness

/-- Cylinder `[0, L) × S ⊆ ℤ^(d + 1)` over a finite base `S ⊆ ℤ^d`. -/
def cyl (d L : ℕ) (S : Finset (Fin d → ℤ)) : Finset (Fin (d + 1) → ℤ) :=
  (Finset.Ico (0 : ℤ) L ×ˢ S).image fun p => Fin.cons p.1 p.2

theorem mem_cyl_iff {d L : ℕ} {S : Finset (Fin d → ℤ)} {x : Fin (d + 1) → ℤ} :
    x ∈ cyl d L S ↔ (0 ≤ x 0 ∧ x 0 < (L : ℤ)) ∧ (fun j : Fin d => x j.succ) ∈ S := by
  simp only [cyl, Finset.mem_image, Finset.mem_product, Finset.mem_Ico, Prod.exists]
  constructor
  · rintro ⟨a, y, ⟨ha, hy⟩, rfl⟩
    refine ⟨by simpa using ha, ?_⟩
    simpa using hy
  · rintro ⟨h0, hy⟩
    refine ⟨x 0, fun j => x j.succ, ⟨h0, hy⟩, ?_⟩
    funext j
    refine Fin.cases ?_ (fun j => ?_) j <;> simp

theorem card_cyl (d L : ℕ) (S : Finset (Fin d → ℤ)) : (cyl d L S).card = L * S.card := by
  unfold cyl
  rw [Finset.card_image_of_injective]
  · simp [Finset.card_product, Int.card_Ico]
  · rintro ⟨a₁, y₁⟩ ⟨a₂, y₂⟩ h
    have ha : a₁ = a₂ := by simpa using congrFun h 0
    have hy : y₁ = y₂ := by
      funext j
      simpa using congrFun h j.succ
    exact Prod.ext ha hy

theorem conveyor_iter (d k : ℕ) (x : Fin (d + 1) → ℤ) (j : Fin (d + 1)) :
    ((conveyor d)^[k] x) j = if j = 0 then x 0 - k else x j := by
  induction k with
  | zero => split_ifs <;> simp_all
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    have hstep : ∀ y : Fin (d + 1) → ℤ, (conveyor d y) j = y j + (-e0 d) j := fun _ => rfl
    rw [hstep, ih]
    by_cases hj : j = 0
    · subst hj; simp only [Pi.neg_apply, e0, Pi.single_eq_same, ite_true]; push_cast; ring
    · simp [hj, e0]

theorem conveyor_cyl_evacuatesForever (d L : ℕ) (hL : 1 ≤ L) (S : Finset (Fin d → ℤ)) :
    EvacuatesForever (conveyor d) (cyl d L S) L := by
  intro x hx
  rw [mem_cyl_iff] at hx
  refine ⟨L, hL, le_rfl, fun k hk hmem => ?_⟩
  rw [mem_cyl_iff] at hmem
  have h0 := hmem.1.1
  rw [conveyor_iter] at h0
  simp only [ite_true] at h0
  omega

theorem conveyor_cyl_crossCount (d L : ℕ) (hL : 1 ≤ L) (S : Finset (Fin d → ℤ)) :
    crossCount (conveyor d) (cyl d L S) = S.card ∧
      (unclosableSet (conveyor d) (cyl d L S)).card = S.card := by
  have hle : crossCount (conveyor d) (cyl d L S) ≤ S.card := by
    rw [crossCount_eq]
    let face : Finset (Fin (d + 1) → ℤ) := S.image (Fin.cons (0 : ℤ))
    have hsub : ((cyl d L S).filter fun x => conveyor d x ∉ cyl d L S) ⊆ face := by
      intro x hx
      obtain ⟨hxQ, hout⟩ := Finset.mem_filter.mp hx
      rw [mem_cyl_iff] at hxQ
      have hx0 : x 0 = 0 := by
        by_contra hne
        apply hout
        rw [mem_cyl_iff]
        have hstep : ∀ j, (conveyor d x) j = if j = 0 then x 0 - 1 else x j := fun j => by
          simpa using conveyor_iter d 1 x j
        refine ⟨?_, ?_⟩
        · rw [hstep 0]; simp only [ite_true]; omega
        · convert hxQ.2 using 1
          funext j; rw [hstep j.succ]; simp
      simp only [face, Finset.mem_image]
      refine ⟨fun j => x j.succ, hxQ.2, ?_⟩
      funext j
      refine Fin.cases ?_ (fun j => ?_) j
      · simp [hx0]
      · simp
    have hface : face.card = S.card := by
      apply Finset.card_image_of_injective
      intro y₁ y₂ h
      funext j
      simpa using congrFun h j.succ
    exact (Finset.card_le_card hsub).trans hface.le
  have hge : S.card ≤ (unclosableSet (conveyor d) (cyl d L S)).card := by
    have h := evacuateForever_card_le_unclosable_mul (conveyor d) (cyl d L S) L
      (conveyor_cyl_evacuatesForever d L hL S)
    rw [card_cyl, mul_comm L] at h
    exact Nat.le_of_mul_le_mul_right h (by omega)
  have hu := card_unclosableSet_le (conveyor d) (cyl d L S)
  exact ⟨le_antisymm hle (hge.trans hu), le_antisymm (hu.trans hle) hge⟩

/-- Upper octant `[L, 2 * L)^d` removed from `[0, 2 * L)^d` to form an L-shaped base. -/
def hiBox (d L : ℕ) : Finset (Fin d → ℤ) :=
  Fintype.piFinset fun _ => Finset.Ico (L : ℤ) ((2 * L : ℕ) : ℤ)

theorem hiBox_subset_box (d L : ℕ) : hiBox d L ⊆ box d (2 * L) := by
  intro x hx
  simp only [hiBox, box, Fintype.mem_piFinset, Finset.mem_Ico] at hx ⊢
  intro j
  exact ⟨by linarith [(hx j).1, (Nat.cast_nonneg L : (0 : ℤ) ≤ L)], (hx j).2⟩

theorem card_hiBox (d L : ℕ) : (hiBox d L).card = L ^ d := by
  simp only [hiBox, Fintype.card_piFinset, Int.card_Ico, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin]
  congr 1; omega

/-- 3D L-shaped base `[0, 2 * L)^3 \ [L, 2 * L)^3`, of exact cardinality `7 * L^3`. -/
def lBase (L : ℕ) : Finset (Fin 3 → ℤ) := box 3 (2 * L) \ hiBox 3 L

theorem card_lBase (L : ℕ) : (lBase L).card = 7 * L ^ 3 := by
  unfold lBase
  rw [Finset.card_sdiff_of_subset (hiBox_subset_box 3 L), card_box, card_hiBox]
  have : (2 * L) ^ 3 = 8 * L ^ 3 := by ring
  omega

/-- 4D L-shaped cylinder `[0, L) × ([0, 2 * L)^3 \ [L, 2 * L)^3)`, of cardinality `7 * L^4`. -/
def lRegion (L : ℕ) : Finset (Fin 4 → ℤ) := cyl 3 L (lBase L)

theorem card_lRegion (L : ℕ) : (lRegion L).card = 7 * L ^ 4 := by
  unfold lRegion
  rw [card_cyl, card_lBase]
  ring

theorem box_subset_lRegion (L : ℕ) : box 4 L ⊆ lRegion L := by
  intro x hx
  simp only [box, Fintype.mem_piFinset, Finset.mem_Ico] at hx
  rw [lRegion, mem_cyl_iff]
  refine ⟨hx 0, ?_⟩
  rw [lBase, Finset.mem_sdiff]
  refine ⟨?_, ?_⟩
  · simp only [box, Fintype.mem_piFinset, Finset.mem_Ico]
    intro j
    have hj := hx j.succ
    exact ⟨hj.1, by push_cast; linarith⟩
  · simp only [hiBox, Fintype.mem_piFinset, Finset.mem_Ico, not_forall]
    refine ⟨0, ?_⟩
    have h1 := (hx (0 : Fin 3).succ).2
    omega

/-- For `L ≥ 1`, `lRegion L` is NOT any box or Cartesian product `Fintype.piFinset B`. -/
theorem lRegion_not_piFinset {L : ℕ} (hL : 1 ≤ L) (B : Fin 4 → Finset ℤ) :
    lRegion L ≠ Fintype.piFinset B := by
  intro heq
  let p₁ : Fin 4 → ℤ := ![0, (L : ℤ), 0, 0]
  let p₂ : Fin 4 → ℤ := ![0, 0, (L : ℤ), (L : ℤ)]
  let p₃ : Fin 4 → ℤ := ![0, (L : ℤ), (L : ℤ), (L : ℤ)]
  have hp₁ : p₁ ∈ lRegion L := by
    rw [lRegion, mem_cyl_iff]
    refine ⟨⟨by simp [p₁], by simp [p₁]; omega⟩, ?_⟩
    rw [lBase, Finset.mem_sdiff]
    refine ⟨?_, ?_⟩
    · simp only [box, Fintype.mem_piFinset, Finset.mem_Ico]
      intro j; fin_cases j <;> simp [p₁] <;> omega
    · simp only [hiBox, Fintype.mem_piFinset, Finset.mem_Ico, not_forall]
      refine ⟨1, ?_⟩
      simp [p₁]
  have hp₂ : p₂ ∈ lRegion L := by
    rw [lRegion, mem_cyl_iff]
    refine ⟨⟨by simp [p₂], by simp [p₂]; omega⟩, ?_⟩
    rw [lBase, Finset.mem_sdiff]
    refine ⟨?_, ?_⟩
    · simp only [box, Fintype.mem_piFinset, Finset.mem_Ico]
      intro j; fin_cases j <;> simp [p₂] <;> omega
    · simp only [hiBox, Fintype.mem_piFinset, Finset.mem_Ico, not_forall]
      refine ⟨0, ?_⟩
      simp [p₂]
  rw [heq, Fintype.mem_piFinset] at hp₁ hp₂
  have hp₃B : p₃ ∈ Fintype.piFinset B := by
    rw [Fintype.mem_piFinset]
    intro j
    fin_cases j
    · simpa [p₃, p₁] using hp₁ 0
    · simpa [p₃, p₁] using hp₁ 1
    · simpa [p₃, p₂] using hp₂ 2
    · simpa [p₃, p₂] using hp₂ 3
  rw [← heq, lRegion, mem_cyl_iff] at hp₃B
  have hnot := (Finset.mem_sdiff.mp hp₃B.2).2
  apply hnot
  simp only [hiBox, Fintype.mem_piFinset, Finset.mem_Ico]
  intro j
  fin_cases j <;> simp [p₃] <;> omega

/-- For `L ≥ 1`, `|lRegion L| = 7 * L^4` is never a fourth power `N^4` (so `lRegion L` cannot
even have the cardinality of a 4-dimensional hypercube). -/
theorem lRegion_card_ne_pow4 {L : ℕ} (hL : 1 ≤ L) (N : ℕ) :
    (lRegion L).card ≠ N ^ 4 := by
  rw [card_lRegion]
  intro heq
  have hN0 : N ≠ 0 := by
    intro h0; subst h0; simp at heq; omega
  have hL0 : L ≠ 0 := by omega
  have h7 : Nat.Prime 7 := by decide
  have hf := congrArg (fun k : ℕ => k.factorization 7) heq
  rw [Nat.factorization_mul (by norm_num) (pow_ne_zero 4 hL0), Finsupp.add_apply,
    h7.factorization_self, Nat.factorization_pow, Nat.factorization_pow,
    Finsupp.smul_apply, Finsupp.smul_apply, smul_eq_mul, smul_eq_mul] at hf
  omega

/-- Radius and odd side length for the `n → ∞` L-shaped witness family. -/
def lRadius (n : ℕ) : ℕ := Nat.floor ((n : ℝ) ^ ((3 : ℝ) / 4))
def lSide (n : ℕ) : ℕ := 2 * lRadius n + 1
def lShapeFamily (n : ℕ) : Finset (Fin 4 → ℤ) := lRegion (lSide n)

/-- **WITNESS (Uniform fatness is strictly weaker than cubes/boxes):**
`lShapeFamily n` in `ℤ^4` (`d = 3`) with `conveyor 3` satisfies EVERY hypothesis of
`nine_fourths_fat_dim_eq_three` (`β = 7`, `C = 3`, `W_n ≍ n^3`, `V_n ≍ n^(9/4)`, exact thrift,
`EvacuatesForever`), yet for EVERY `n : ℕ`, `lShapeFamily n` is NOT any box/Cartesian product
and does not even have the cardinality of a 4-cube. -/
theorem lShapeFamily_witness :
    let Q := lShapeFamily
    let σ : ℕ → Equiv.Perm (Fin 4 → ℤ) := fun _ => conveyor 3
    let T := lSide
    let V : ℕ → ℕ := fun n => (unclosableSet (conveyor 3) (Q n)).card
    let x : ℕ → Fin 4 → ℤ := fun n _ => (lRadius n : ℤ)
    let r := lRadius
    (∀ n, Local (σ n)) ∧
      (∀ n, EvacuatesForever (σ n) (Q n) (T n)) ∧
      (∀ n, V n = crossCount (σ n) (Q n) ∧ V n * T n = (Q n).card) ∧
      UniformlyFat 7 Q x r ∧
      (∀ᶠ n : ℕ in atTop, (T n : ℝ) ≤ 3 * (r n : ℝ)) ∧
      (∀ᶠ n : ℕ in atTop, 7 * (n : ℝ) ^ (3 : ℝ) ≤ ((Q n).card : ℝ) ∧
        ((Q n).card : ℝ) ≤ 567 * (n : ℝ) ^ (3 : ℝ)) ∧
      (∀ᶠ n : ℕ in atTop, 7 * (n : ℝ) ^ ((9 : ℝ) / 4) ≤ (V n : ℝ) ∧
        (V n : ℝ) ≤ 189 * (n : ℝ) ^ ((9 : ℝ) / 4)) ∧
      (∀ n, ∀ B : Fin 4 → Finset ℤ, Q n ≠ Fintype.piFinset B) ∧
      (∀ n, ∀ N : ℕ, (Q n).card ≠ N ^ 4) := by
  intro Q σ T V x r
  have hside_bounds : ∀ n : ℕ, 1 ≤ n →
      (n : ℝ) ^ ((3 : ℝ) / 4) ≤ (lSide n : ℝ) ∧
        (lSide n : ℝ) ≤ 3 * (n : ℝ) ^ ((3 : ℝ) / 4) := by
    intro n hn
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hpow1 : (1 : ℝ) ≤ (n : ℝ) ^ ((3 : ℝ) / 4) := Real.one_le_rpow hn1 (by norm_num)
    have hfl_le : (lRadius n : ℝ) ≤ (n : ℝ) ^ ((3 : ℝ) / 4) :=
      Nat.floor_le (by linarith)
    have hfl_lt : (n : ℝ) ^ ((3 : ℝ) / 4) < (lRadius n : ℝ) + 1 :=
      Nat.lt_floor_add_one _
    have hsideR : (lSide n : ℝ) = 2 * (lRadius n : ℝ) + 1 := by
      unfold lSide; push_cast; ring
    have hrnn : (0 : ℝ) ≤ (lRadius n : ℝ) := Nat.cast_nonneg _
    rw [hsideR]
    exact ⟨by linarith, by linarith⟩
  refine ⟨fun _ => conveyor_local 3,
    fun n => conveyor_cyl_evacuatesForever 3 (lSide n) (by unfold lSide; omega) (lBase (lSide n)),
    fun n => ?_, ?_, ?_, ?_, ?_,
    fun n B => lRegion_not_piFinset (by unfold lSide; omega) B,
    fun n N => lRegion_card_ne_pow4 (by unfold lSide; omega) N⟩
  · have hcc := conveyor_cyl_crossCount 3 (lSide n) (by unfold lSide; omega) (lBase (lSide n))
    refine ⟨?_, ?_⟩
    · dsimp only [V, σ, Q, lShapeFamily, lRegion]
      rw [hcc.1, hcc.2]
    · show (unclosableSet (conveyor 3) (lRegion (lSide n))).card * lSide n = (lRegion (lSide n)).card
      rw [lRegion, hcc.2, card_cyl, mul_comm]
  · refine Eventually.of_forall fun n => ⟨?_, ?_⟩
    · exact (box_odd_isFat 4 (lRadius n)).1.trans (box_subset_lRegion (lSide n))
    · change ((lRegion (lSide n)).card : ℝ) ≤ 7 * ((2 * lRadius n + 1 : ℕ) : ℝ) ^ 4
      rw [card_lRegion, lSide]
      push_cast
      exact le_rfl
  · filter_upwards [eventually_ge_atTop 1] with n hn
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hpow1 : (1 : ℝ) ≤ (n : ℝ) ^ ((3 : ℝ) / 4) := Real.one_le_rpow hn1 (by norm_num)
    have hr1 : 1 ≤ lRadius n := Nat.le_floor (by exact_mod_cast hpow1)
    have hr1R : (1 : ℝ) ≤ (lRadius n : ℝ) := by exact_mod_cast hr1
    change (lSide n : ℝ) ≤ 3 * (lRadius n : ℝ)
    unfold lSide; push_cast; linarith
  · filter_upwards [eventually_ge_atTop 1] with n hn
    obtain ⟨hlo, hhi⟩ := hside_bounds n hn
    have hn0 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    have hpow4 : ((n : ℝ) ^ ((3 : ℝ) / 4)) ^ 4 = (n : ℝ) ^ (3 : ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hn0]; norm_num
    change 7 * (n : ℝ) ^ (3 : ℝ) ≤ ((lRegion (lSide n)).card : ℝ) ∧
      ((lRegion (lSide n)).card : ℝ) ≤ 567 * (n : ℝ) ^ (3 : ℝ)
    rw [card_lRegion]
    push_cast
    constructor
    · rw [← hpow4]
      have := pow_le_pow_left₀ (Real.rpow_nonneg hn0 _) hlo 4
      linarith
    · have := pow_le_pow_left₀ (Nat.cast_nonneg _) hhi 4
      rw [mul_pow, hpow4, show (3 : ℝ) ^ 4 = 81 by norm_num] at this
      linarith
  · filter_upwards [eventually_ge_atTop 1] with n hn
    obtain ⟨hlo, hhi⟩ := hside_bounds n hn
    have hn0 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    have hpow3 : ((n : ℝ) ^ ((3 : ℝ) / 4)) ^ 3 = (n : ℝ) ^ ((9 : ℝ) / 4) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hn0]; norm_num
    have hcc := conveyor_cyl_crossCount 3 (lSide n) (by unfold lSide; omega) (lBase (lSide n))
    change 7 * (n : ℝ) ^ ((9 : ℝ) / 4) ≤ ((unclosableSet (conveyor 3) (lRegion (lSide n))).card : ℝ) ∧
      ((unclosableSet (conveyor 3) (lRegion (lSide n))).card : ℝ) ≤ 189 * (n : ℝ) ^ ((9 : ℝ) / 4)
    rw [lRegion, hcc.2, card_lBase]
    push_cast
    constructor
    · rw [← hpow3]
      have := pow_le_pow_left₀ (Real.rpow_nonneg hn0 _) hlo 3
      linarith
    · have := pow_le_pow_left₀ (Nat.cast_nonneg _) hhi 3
      rw [mul_pow, hpow3] at this
      norm_num at this
      linarith

end NonBoxWitness

/-! ## §5. Counterexamples Excluded for the Right Reason -/

section Counterexamples

/-- Rectangular box `[0, L₀) × [0, L₁)^d ⊆ ℤ^(d + 1)` (matching `Joint.lean`). -/
def rectBox (d L₀ L₁ : ℕ) : Finset (Fin (d + 1) → ℤ) := cyl d L₀ (box d L₁)

theorem card_rectBox (d L₀ L₁ : ℕ) : (rectBox d L₀ L₁).card = L₀ * L₁ ^ d := by
  rw [rectBox, card_cyl, card_box]

/-- Any `ℓ_∞`-ball contained in `rectBox d L₀ L₁` has diameter `2 * r + 1 ≤ L₀` (and `≤ L₁`
when `d ≥ 1`). -/
theorem ballFinset_subset_rectBox_le {d L₀ L₁ r : ℕ} {x₀ : Fin (d + 1) → ℤ}
    (h : ballFinset x₀ r ⊆ rectBox d L₀ L₁) :
    2 * r + 1 ≤ L₀ ∧ (1 ≤ d → 2 * r + 1 ≤ L₁) := by
  have h0 : 2 * r + 1 ≤ L₀ := by
    let pLo : Fin (d + 1) → ℤ := fun j => if j = 0 then x₀ 0 - r else x₀ j
    let pHi : Fin (d + 1) → ℤ := fun j => if j = 0 then x₀ 0 + r else x₀ j
    have hpLo : pLo ∈ ballFinset x₀ r := by
      rw [mem_ballFinset_iff]; intro j
      by_cases hj : j = 0
      · subst hj; simp [pLo]
      · simp [pLo, hj]
    have hpHi : pHi ∈ ballFinset x₀ r := by
      rw [mem_ballFinset_iff]; intro j
      by_cases hj : j = 0
      · subst hj; simp [pHi]
      · simp [pHi, hj]
    have hL := (mem_cyl_iff.mp (h hpLo)).1
    have hH := (mem_cyl_iff.mp (h hpHi)).1
    simp only [pLo, pHi, ite_true] at hL hH
    omega
  refine ⟨h0, fun hd => ?_⟩
  let j₁ : Fin d := ⟨0, by omega⟩
  let pLo : Fin (d + 1) → ℤ := fun j => if j = j₁.succ then x₀ j₁.succ - r else x₀ j
  let pHi : Fin (d + 1) → ℤ := fun j => if j = j₁.succ then x₀ j₁.succ + r else x₀ j
  have hpLo : pLo ∈ ballFinset x₀ r := by
    rw [mem_ballFinset_iff]; intro j
    by_cases hj : j = j₁.succ
    · subst hj; simp [pLo]
    · simp [pLo, hj]
  have hpHi : pHi ∈ ballFinset x₀ r := by
    rw [mem_ballFinset_iff]; intro j
    by_cases hj : j = j₁.succ
    · subst hj; simp [pHi]
    · simp [pHi, hj]
  have hL := (mem_cyl_iff.mp (h hpLo)).2
  have hH := (mem_cyl_iff.mp (h hpHi)).2
  simp only [box, Fintype.mem_piFinset, Finset.mem_Ico] at hL hH
  have hL1 := hL j₁
  have hH1 := hH j₁
  simp only [pLo, pHi, ite_true] at hL1 hH1
  omega

/-- **COUNTEREXAMPLE CHECK 1 (Thin slab fails uniform fatness):**
for `d ≥ 1` and any `M_n → ∞`, the thin slab family `Q_n = [0, 1) × [0, M_n)^d` is local,
unclosable, and thrifty (`T_n = 1`, `V_n = M_n^d`), and fails `UniformlyFat β` for EVERY `β`. -/
theorem thin_slab_not_uniformly_fat {d : ℕ} (hd : 1 ≤ d) {M : ℕ → ℕ}
    (hM : Tendsto M atTop atTop) :
    let Q : ℕ → Finset (Fin (d + 1) → ℤ) := fun n => rectBox d 1 (M n)
    (∀ n, Local (conveyor d) ∧ EvacuatesForever (conveyor d) (Q n) 1 ∧
      crossCount (conveyor d) (Q n) = (M n) ^ d ∧
      crossCount (conveyor d) (Q n) * 1 = (Q n).card) ∧
      (∀ (β : ℝ) (x : ℕ → Fin (d + 1) → ℤ) (r : ℕ → ℕ), ¬ UniformlyFat β Q x r) := by
  intro Q
  refine ⟨fun n => ?_, fun β x r hfat => ?_⟩
  · have hcc := conveyor_cyl_crossCount d 1 le_rfl (box d (M n))
    rw [card_box] at hcc
    refine ⟨conveyor_local d, conveyor_cyl_evacuatesForever d 1 le_rfl (box d (M n)),
      hcc.1, ?_⟩
    dsimp only [Q, rectBox]
    rw [hcc.1, card_cyl, card_box]; ring
  · obtain ⟨B, hB⟩ := exists_nat_gt β
    have hMb : ∀ᶠ n in atTop, B ≤ M n := hM.eventually (eventually_ge_atTop B)
    have hM1 : ∀ᶠ n in atTop, 1 ≤ M n := hM.eventually (eventually_ge_atTop 1)
    obtain ⟨n, hfn, hBn, h1n⟩ := (hfat.and (hMb.and hM1)).exists
    have hr0 : 2 * r n + 1 ≤ 1 := (ballFinset_subset_rectBox_le hfn.1).1
    have hpow1 : ((2 * r n + 1 : ℕ) : ℝ) ^ (d + 1) = 1 := by
      have : 2 * r n + 1 = 1 := by omega
      rw [this]; norm_num
    have hcard : ((Q n).card : ℝ) ≤ β := by
      have h2 := hfn.2
      rw [hpow1, mul_one] at h2
      exact h2
    have hgeB : (B : ℝ) ≤ ((Q n).card : ℝ) := by
      change (B : ℝ) ≤ ((rectBox d 1 (M n)).card : ℝ)
      rw [card_rectBox, one_mul]
      have h1 : M n ≤ (M n) ^ d := Nat.le_self_pow (by omega) (M n)
      exact_mod_cast hBn.trans h1
    linarith

/-- Side lengths for the scaled `d = 1` rectangle family (scaling `counterexample_rect_dim1`). -/
def rectL0 (n : ℕ) : ℕ := Nat.floor ((n : ℝ) ^ ((3 : ℝ) / 4)) + 1
def rectL1 (n : ℕ) : ℕ := (rectL0 n) ^ 3
def rectDim1Family (n : ℕ) : Finset (Fin 2 → ℤ) := rectBox 1 (rectL0 n) (rectL1 n)

/-- **COUNTEREXAMPLE CHECK 2 (Scaled `d = 1` rectangle fails uniform fatness):**
`rectDim1Family n = [0, L₀(n)) × [0, L₀(n)^3) ⊂ ℤ^2` (`d = 1 < 3`) satisfies EVERY hypothesis
of `nine_fourths_fat_dim_ge_three` (`Local`, `EvacuatesForever`, exact thrift, `W_n ≍ n^3`,
`V_n ≍ n^(9/4)`, `log T_n / log n → 3/4`) EXCEPT uniform fatness, which fails for EVERY `β`
because its fatness ratio `|Q_n| / (2 * r_n + 1)^2 ≥ L₀(n)^2 → ∞`. -/
theorem rect_dim1_family_not_uniformly_fat :
    let Q := rectDim1Family
    let σ : ℕ → Equiv.Perm (Fin 2 → ℤ) := fun _ => conveyor 1
    let T := rectL0
    let V : ℕ → ℕ := fun n => (unclosableSet (conveyor 1) (Q n)).card
    (∀ n, Local (σ n)) ∧
      (∀ n, EvacuatesForever (σ n) (Q n) (T n)) ∧
      (∀ n, V n = crossCount (σ n) (Q n) ∧ V n = rectL1 n ∧ V n * T n = (Q n).card) ∧
      (∀ᶠ n : ℕ in atTop, 1 * (n : ℝ) ^ (3 : ℝ) ≤ ((Q n).card : ℝ) ∧
        ((Q n).card : ℝ) ≤ 16 * (n : ℝ) ^ (3 : ℝ)) ∧
      (∀ᶠ n : ℕ in atTop, 1 * (n : ℝ) ^ ((9 : ℝ) / 4) ≤ (V n : ℝ) ∧
        (V n : ℝ) ≤ 8 * (n : ℝ) ^ ((9 : ℝ) / 4)) ∧
      Tendsto (fun n : ℕ => Real.log (T n : ℝ) / Real.log (n : ℝ)) atTop (𝓝 ((3 : ℝ) / 4)) ∧
      (∀ (β : ℝ) (x : ℕ → Fin 2 → ℤ) (r : ℕ → ℕ), ¬ UniformlyFat β Q x r) := by
  intro Q σ T V
  have hL0_bounds : ∀ n : ℕ, 1 ≤ n →
      (n : ℝ) ^ ((3 : ℝ) / 4) ≤ (rectL0 n : ℝ) ∧
        (rectL0 n : ℝ) ≤ 2 * (n : ℝ) ^ ((3 : ℝ) / 4) := by
    intro n hn
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hpow1 : (1 : ℝ) ≤ (n : ℝ) ^ ((3 : ℝ) / 4) := Real.one_le_rpow hn1 (by norm_num)
    have hfl_le : (Nat.floor ((n : ℝ) ^ ((3 : ℝ) / 4)) : ℝ) ≤ (n : ℝ) ^ ((3 : ℝ) / 4) :=
      Nat.floor_le (by linarith)
    have hfl_lt : (n : ℝ) ^ ((3 : ℝ) / 4) < (Nat.floor ((n : ℝ) ^ ((3 : ℝ) / 4)) : ℝ) + 1 :=
      Nat.lt_floor_add_one _
    have hR : (rectL0 n : ℝ) = (Nat.floor ((n : ℝ) ^ ((3 : ℝ) / 4)) : ℝ) + 1 := by
      unfold rectL0; push_cast; ring
    rw [hR]
    exact ⟨by linarith, by linarith⟩
  have hW : ∀ᶠ n : ℕ in atTop, 1 * (n : ℝ) ^ (3 : ℝ) ≤ ((Q n).card : ℝ) ∧
      ((Q n).card : ℝ) ≤ 16 * (n : ℝ) ^ (3 : ℝ) := by
    filter_upwards [eventually_ge_atTop 1] with n hn
    obtain ⟨hlo, hhi⟩ := hL0_bounds n hn
    have hn0 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    have hpow4 : ((n : ℝ) ^ ((3 : ℝ) / 4)) ^ 4 = (n : ℝ) ^ (3 : ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hn0]; norm_num
    have hcard : (Q n).card = (rectL0 n) ^ 4 := by
      change (rectBox 1 (rectL0 n) (rectL1 n)).card = (rectL0 n) ^ 4
      rw [card_rectBox, rectL1]; ring
    rw [hcard]
    push_cast
    constructor
    · rw [one_mul, ← hpow4]
      exact pow_le_pow_left₀ (Real.rpow_nonneg hn0 _) hlo 4
    · have := pow_le_pow_left₀ (Nat.cast_nonneg _) hhi 4
      rw [mul_pow, hpow4, show (2 : ℝ) ^ 4 = 16 by norm_num] at this
      exact this
  have hV : ∀ᶠ n : ℕ in atTop, 1 * (n : ℝ) ^ ((9 : ℝ) / 4) ≤ (V n : ℝ) ∧
      (V n : ℝ) ≤ 8 * (n : ℝ) ^ ((9 : ℝ) / 4) := by
    filter_upwards [eventually_ge_atTop 1] with n hn
    obtain ⟨hlo, hhi⟩ := hL0_bounds n hn
    have hn0 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    have hpow3 : ((n : ℝ) ^ ((3 : ℝ) / 4)) ^ 3 = (n : ℝ) ^ ((9 : ℝ) / 4) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hn0]; norm_num
    have hcc := conveyor_cyl_crossCount 1 (rectL0 n) (by unfold rectL0; omega) (box 1 (rectL1 n))
    rw [card_box, pow_one] at hcc
    have hVeq : V n = (rectL0 n) ^ 3 := by
      change (unclosableSet (conveyor 1) (rectBox 1 (rectL0 n) (rectL1 n))).card = (rectL0 n) ^ 3
      rw [rectBox, hcc.2, rectL1]
    rw [hVeq]
    push_cast
    constructor
    · rw [one_mul, ← hpow3]
      exact pow_le_pow_left₀ (Real.rpow_nonneg hn0 _) hlo 3
    · have := pow_le_pow_left₀ (Nat.cast_nonneg _) hhi 3
      rw [mul_pow, hpow3] at this
      norm_num at this
      exact this
  have hT : Tendsto (fun n : ℕ => Real.log (T n : ℝ) / Real.log (n : ℝ)) atTop (𝓝 ((3 : ℝ) / 4)) := by
    refine tendsto_log_div_log_of_theta (c := 1) (C := 2) zero_lt_one (by norm_num) ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    obtain ⟨hlo, hhi⟩ := hL0_bounds n hn
    exact ⟨by simpa using hlo, hhi⟩
  refine ⟨fun _ => conveyor_local 1,
    fun n => conveyor_cyl_evacuatesForever 1 (rectL0 n) (by unfold rectL0; omega) (box 1 (rectL1 n)),
    fun n => ?_, hW, hV, hT, fun β x r hfat => ?_⟩
  · have hcc := conveyor_cyl_crossCount 1 (rectL0 n) (by unfold rectL0; omega) (box 1 (rectL1 n))
    rw [card_box, pow_one] at hcc
    refine ⟨?_, hcc.2, ?_⟩
    · dsimp only [V, σ, Q, rectDim1Family, rectBox]
      rw [hcc.1, hcc.2]
    · change (unclosableSet (conveyor 1) (rectBox 1 (rectL0 n) (rectL1 n))).card * rectL0 n =
        (rectBox 1 (rectL0 n) (rectL1 n)).card
      rw [rectBox, hcc.2, card_cyl, card_box, pow_one, mul_comm]
  · obtain ⟨B, hB⟩ := exists_nat_gt β
    have hlarge : ∀ᶠ n : ℕ in atTop, B ≤ (rectL0 n) ^ 2 := by
      filter_upwards [eventually_ge_atTop (max 1 (B ^ 2))] with n hn
      have hn1 : 1 ≤ n := le_trans (le_max_left _ _) hn
      have hnB : B ^ 2 ≤ n := le_trans (le_max_right _ _) hn
      have hlo := (hL0_bounds n hn1).1
      have hsq : ((n : ℝ) ^ ((3 : ℝ) / 4)) ^ 2 ≤ (rectL0 n : ℝ) ^ 2 :=
        pow_le_pow_left₀ (Real.rpow_nonneg (Nat.cast_nonneg n) _) hlo 2
      have hpow2 : (B : ℝ) ≤ ((n : ℝ) ^ ((3 : ℝ) / 4)) ^ 2 := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg n)]
        norm_num
        have hB2R : ((B : ℝ) ^ 2) ≤ (n : ℝ) := by exact_mod_cast hnB
        have h1 : (B : ℝ) ≤ (n : ℝ) := by
          have hBnn : (0 : ℝ) ≤ (B : ℝ) := Nat.cast_nonneg B
          have : (B : ℝ) ≤ (B : ℝ) ^ 2 := by
            rcases Nat.eq_zero_or_pos B with rfl | hBp
            · simp
            · have : (1 : ℝ) ≤ (B : ℝ) := by exact_mod_cast hBp
              nlinarith
          linarith
        have hn1R : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
        have h2 : (n : ℝ) ≤ (n : ℝ) ^ ((3 : ℝ) / 2) := by
          calc (n : ℝ) = (n : ℝ) ^ (1 : ℝ) := (Real.rpow_one _).symm
            _ ≤ (n : ℝ) ^ ((3 : ℝ) / 2) := Real.rpow_le_rpow_of_exponent_le hn1R (by norm_num)
        linarith
      exact_mod_cast (hpow2.trans hsq)
    obtain ⟨n, hfn, hBn⟩ := (hfat.and hlarge).exists
    have hrle : 2 * r n + 1 ≤ rectL0 n := (ballFinset_subset_rectBox_le hfn.1).1
    have hcard : (Q n).card = (rectL0 n) ^ 4 := by
      change (rectBox 1 (rectL0 n) (rectL1 n)).card = (rectL0 n) ^ 4
      rw [card_rectBox, rectL1]; ring
    have hL0pos : (0 : ℝ) < ((rectL0 n : ℝ) ^ 2) := by
      have : 0 < rectL0 n := by unfold rectL0; omega
      positivity
    have hfat2 : ((rectL0 n : ℝ) ^ 2) * ((rectL0 n : ℝ) ^ 2) ≤ β * ((rectL0 n : ℝ) ^ 2) := by
      have h1 : ((Q n).card : ℝ) ≤ β * ((2 * r n + 1 : ℕ) : ℝ) ^ 2 := hfn.2
      rw [hcard] at h1
      push_cast at h1
      have hβnn : 0 ≤ β := by linarith [hfn.one_le_beta]
      have h2 : (2 * (r n : ℝ) + 1) ^ 2 ≤ (rectL0 n : ℝ) ^ 2 := by
        have : ((2 * r n + 1 : ℕ) : ℝ) ^ 2 ≤ (rectL0 n : ℝ) ^ 2 := by
          exact_mod_cast Nat.pow_le_pow_left hrle 2
        simpa using this
      have h3 : ((rectL0 n : ℝ) ^ 4) ≤ β * ((rectL0 n : ℝ) ^ 2) :=
        h1.trans (mul_le_mul_of_nonneg_left h2 hβnn)
      linarith [show (rectL0 n : ℝ) ^ 2 * (rectL0 n : ℝ) ^ 2 = (rectL0 n : ℝ) ^ 4 by ring]
    have hleβ : ((rectL0 n : ℝ) ^ 2) ≤ β := le_of_mul_le_mul_right hfat2 hL0pos
    have hgeB : (B : ℝ) ≤ (rectL0 n : ℝ) ^ 2 := by exact_mod_cast hBn
    linarith

/-! ### Counterexample Check 3: Sharpness of `T_n ≤ C * r_n` in Theorem 2 (`d = 7` snake family) -/

/-- 2D boustrophedon snake on `[0, L)^2` for odd `L = 2 * r + 1` (`L ≥ 1`).
Enters along `b = 0` from `a < 0`, snakes through all `L^2` sites of `[0, L)^2` in `L^2` steps,
and exits permanently along `b = L - 1` to `a ≥ L`. -/
private def snake2DFun (L : ℕ) (p : ℤ × ℤ) : ℤ × ℤ :=
  if L = 1 then
    if p.2 = 0 then (p.1 + 1, 0) else p
  else if p.2 = 0 ∧ p.1 ≤ (L : ℤ) - 1 then
    if p.1 < (L : ℤ) - 1 then (p.1 + 1, 0) else ((L : ℤ) - 1, 1)
  else if 0 < p.2 ∧ p.2 < (L : ℤ) - 1 ∧ 0 ≤ p.1 ∧ p.1 ≤ (L : ℤ) - 1 then
    if p.2 % 2 = 0 then
      if p.1 < (L : ℤ) - 1 then (p.1 + 1, p.2) else ((L : ℤ) - 1, p.2 + 1)
    else
      if 0 < p.1 then (p.1 - 1, p.2) else (0, p.2 + 1)
  else if p.2 = (L : ℤ) - 1 ∧ 0 ≤ p.1 then
    (p.1 + 1, (L : ℤ) - 1)
  else p

private def snake2DInv (L : ℕ) (p : ℤ × ℤ) : ℤ × ℤ :=
  if L = 1 then
    if p.2 = 0 then (p.1 - 1, 0) else p
  else if p.2 = 0 ∧ p.1 ≤ (L : ℤ) - 1 then
    (p.1 - 1, 0)
  else if 0 < p.2 ∧ p.2 < (L : ℤ) - 1 ∧ 0 ≤ p.1 ∧ p.1 ≤ (L : ℤ) - 1 then
    if p.2 % 2 = 0 then
      if 0 < p.1 then (p.1 - 1, p.2) else (0, p.2 - 1)
    else
      if p.1 < (L : ℤ) - 1 then (p.1 + 1, p.2) else ((L : ℤ) - 1, p.2 - 1)
  else if p.2 = (L : ℤ) - 1 ∧ 0 ≤ p.1 then
    if 0 < p.1 then (p.1 - 1, (L : ℤ) - 1) else (0, (L : ℤ) - 2)
  else p

private theorem snake2D_left_inv {r : ℕ} (p : ℤ × ℤ) :
    snake2DInv (2 * r + 1) (snake2DFun (2 * r + 1) p) = p := by
  rcases p with ⟨a, b⟩
  rcases r with _ | r
  · unfold snake2DFun snake2DInv
    by_cases hb : b = 0 <;> simp [hb]
  · set L : ℕ := 2 * (r + 1) + 1
    have hL1 : L ≠ 1 := by omega
    have hL3 : (3 : ℤ) ≤ (L : ℤ) := by omega
    have hLodd : ((L : ℤ) - 1) % 2 = 0 := by omega
    by_cases hb0 : b = 0 ∧ a ≤ (L : ℤ) - 1
    · rcases hb0 with ⟨rfl, ha⟩
      by_cases halt : a < (L : ℤ) - 1
      · have hf : snake2DFun L (a, 0) = (a + 1, 0) := by
          unfold snake2DFun; split_ifs <;> first | rfl | omega
        rw [hf]; unfold snake2DInv; split_ifs <;> ext <;> omega
      · have haeq : a = (L : ℤ) - 1 := by omega
        subst haeq
        have hf : snake2DFun L ((L : ℤ) - 1, 0) = ((L : ℤ) - 1, 1) := by
          unfold snake2DFun; split_ifs <;> first | rfl | omega
        rw [hf]; unfold snake2DInv; split_ifs <;> ext <;> omega
    · by_cases hbmid : 0 < b ∧ b < (L : ℤ) - 1 ∧ 0 ≤ a ∧ a ≤ (L : ℤ) - 1
      · rcases hbmid with ⟨hbpos, hblt, ha0, hale⟩
        by_cases hbev : b % 2 = 0
        · by_cases halt : a < (L : ℤ) - 1
          · have hf : snake2DFun L (a, b) = (a + 1, b) := by
              unfold snake2DFun; split_ifs <;> first | rfl | omega
            rw [hf]; unfold snake2DInv; split_ifs <;> ext <;> omega
          · have haeq : a = (L : ℤ) - 1 := by omega
            subst haeq
            have hf : snake2DFun L ((L : ℤ) - 1, b) = ((L : ℤ) - 1, b + 1) := by
              unfold snake2DFun; split_ifs <;> first | rfl | omega
            rw [hf]; unfold snake2DInv; split_ifs <;> ext <;> omega
        · by_cases ha_pos : 0 < a
          · have hf : snake2DFun L (a, b) = (a - 1, b) := by
              unfold snake2DFun; split_ifs <;> first | rfl | omega
            rw [hf]; unfold snake2DInv; split_ifs <;> ext <;> omega
          · have haeq : a = 0 := by omega
            subst haeq
            have hf : snake2DFun L (0, b) = (0, b + 1) := by
              unfold snake2DFun; split_ifs <;> first | rfl | omega
            rw [hf]; unfold snake2DInv; split_ifs <;> ext <;> omega
      · by_cases hblast : b = (L : ℤ) - 1 ∧ 0 ≤ a
        · rcases hblast with ⟨rfl, ha0⟩
          have hf : snake2DFun L (a, (L : ℤ) - 1) = (a + 1, (L : ℤ) - 1) := by
            unfold snake2DFun; split_ifs <;> first | rfl | omega
          rw [hf]; unfold snake2DInv; split_ifs <;> ext <;> omega
        · have hf : snake2DFun L (a, b) = (a, b) := by
            unfold snake2DFun; split_ifs <;> first | rfl | omega
          rw [hf]; unfold snake2DInv; split_ifs <;> first | rfl | omega

private theorem snake2D_right_inv {r : ℕ} (p : ℤ × ℤ) :
    snake2DFun (2 * r + 1) (snake2DInv (2 * r + 1) p) = p := by
  rcases p with ⟨a, b⟩
  rcases r with _ | r
  · unfold snake2DFun snake2DInv
    by_cases hb : b = 0 <;> simp [hb]
  · set L : ℕ := 2 * (r + 1) + 1
    have hL1 : L ≠ 1 := by omega
    have hL3 : (3 : ℤ) ≤ (L : ℤ) := by omega
    have hLodd : ((L : ℤ) - 1) % 2 = 0 := by omega
    by_cases hb0 : b = 0 ∧ a ≤ (L : ℤ) - 1
    · rcases hb0 with ⟨rfl, ha⟩
      have hi : snake2DInv L (a, 0) = (a - 1, 0) := by
        unfold snake2DInv; split_ifs <;> first | rfl | omega
      rw [hi]; unfold snake2DFun; split_ifs <;> ext <;> omega
    · by_cases hbmid : 0 < b ∧ b < (L : ℤ) - 1 ∧ 0 ≤ a ∧ a ≤ (L : ℤ) - 1
      · rcases hbmid with ⟨hbpos, hblt, ha0, hale⟩
        by_cases hbev : b % 2 = 0
        · by_cases ha_pos : 0 < a
          · have hi : snake2DInv L (a, b) = (a - 1, b) := by
              unfold snake2DInv; split_ifs <;> first | rfl | omega
            rw [hi]; unfold snake2DFun; split_ifs <;> ext <;> omega
          · have haeq : a = 0 := by omega
            subst haeq
            have hi : snake2DInv L (0, b) = (0, b - 1) := by
              unfold snake2DInv; split_ifs <;> first | rfl | omega
            rw [hi]; unfold snake2DFun; split_ifs <;> ext <;> omega
        · by_cases halt : a < (L : ℤ) - 1
          · have hi : snake2DInv L (a, b) = (a + 1, b) := by
              unfold snake2DInv; split_ifs <;> first | rfl | omega
            rw [hi]; unfold snake2DFun; split_ifs <;> ext <;> omega
          · have haeq : a = (L : ℤ) - 1 := by omega
            subst haeq
            have hi : snake2DInv L ((L : ℤ) - 1, b) = ((L : ℤ) - 1, b - 1) := by
              unfold snake2DInv; split_ifs <;> first | rfl | omega
            rw [hi]; unfold snake2DFun; split_ifs <;> ext <;> omega
      · by_cases hblast : b = (L : ℤ) - 1 ∧ 0 ≤ a
        · rcases hblast with ⟨rfl, ha0⟩
          by_cases ha_pos : 0 < a
          · have hi : snake2DInv L (a, (L : ℤ) - 1) = (a - 1, (L : ℤ) - 1) := by
              unfold snake2DInv; split_ifs <;> first | rfl | omega
            rw [hi]; unfold snake2DFun; split_ifs <;> ext <;> omega
          · have haeq : a = 0 := by omega
            subst haeq
            have hi : snake2DInv L (0, (L : ℤ) - 1) = (0, (L : ℤ) - 2) := by
              unfold snake2DInv; split_ifs <;> first | rfl | omega
            rw [hi]; unfold snake2DFun; split_ifs <;> ext <;> omega
        · have hi : snake2DInv L (a, b) = (a, b) := by
            unfold snake2DInv; split_ifs <;> first | rfl | omega
          rw [hi]; unfold snake2DFun; split_ifs <;> first | rfl | omega

private theorem snake2D_local (L : ℕ) (p : ℤ × ℤ) :
    |(snake2DFun L p).1 - p.1| ≤ 1 ∧ |(snake2DFun L p).2 - p.2| ≤ 1 := by
  rcases p with ⟨a, b⟩
  unfold snake2DFun
  split_ifs <;> simp_all [abs_le] <;> omega

/-- Step index inside `[0, L)^2` along the boustrophedon path, from `0` to `L^2 - 1`. -/
private def snakeIdx (L : ℕ) (a b : ℕ) : ℕ :=
  b * L + if b % 2 = 0 then a else L - 1 - a

private theorem snake2D_exit_iter {r : ℕ} (k : ℕ) :
    (snake2DFun (2 * r + 1))^[k] ((2 * r : ℤ), (2 * r : ℤ)) =
      ((2 * r : ℤ) + (k : ℤ), (2 * r : ℤ)) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih]
    unfold snake2DFun
    rcases r with _ | r
    · simp
    · split_ifs <;> ext <;> dsimp only <;> omega

private theorem snake2D_step_idx {r a b : ℕ} (ha : a < 2 * r + 1) (hb : b < 2 * r + 1)
    (hlt : snakeIdx (2 * r + 1) a b + 1 < (2 * r + 1) ^ 2) :
    ∃ a' b', a' < 2 * r + 1 ∧ b' < 2 * r + 1 ∧
      snake2DFun (2 * r + 1) ((a : ℤ), (b : ℤ)) = ((a' : ℤ), (b' : ℤ)) ∧
      snakeIdx (2 * r + 1) a' b' = snakeIdx (2 * r + 1) a b + 1 := by
  set L := 2 * r + 1
  have hL1 : L ≠ 1 := by
    intro h1; rw [h1] at hlt; omega
  have hnotlast : ¬ (a = L - 1 ∧ b = L - 1) := by
    rintro ⟨rfl, rfl⟩
    have hidx : snakeIdx L (L - 1) (L - 1) = L ^ 2 - 1 := by
      unfold snakeIdx
      have hev : (L - 1) % 2 = 0 := by omega
      rw [hev]; simp
      have hmul : (L - 1) * L + (L - 1) + 1 = L * L := by
        zify [show 1 ≤ L by omega]; ring
      rw [sq]; omega
    omega
  by_cases hb0 : b = 0
  · subst hb0
    by_cases haL : a < L - 1
    · refine ⟨a + 1, 0, by omega, by omega, ?_, ?_⟩
      · unfold snake2DFun; split_ifs <;> ext <;> push_cast <;> omega
      · unfold snakeIdx; simp
    · refine ⟨L - 1, 1, by omega, by omega, ?_, ?_⟩
      · unfold snake2DFun; split_ifs <;> ext <;> push_cast <;> omega
      · unfold snakeIdx; simp; omega
  · by_cases hbLast : b = L - 1
    · subst hbLast
      have haL : a < L - 1 := by omega
      refine ⟨a + 1, L - 1, by omega, by omega, ?_, ?_⟩
      · unfold snake2DFun; split_ifs <;> ext <;> push_cast <;> omega
      · unfold snakeIdx
        have hev : (L - 1) % 2 = 0 := by omega
        simp [hev]; omega
    · by_cases hbeven : b % 2 = 0
      · by_cases haL : a < L - 1
        · refine ⟨a + 1, b, by omega, by omega, ?_, ?_⟩
          · unfold snake2DFun; split_ifs <;> ext <;> push_cast <;> omega
          · unfold snakeIdx; simp [hbeven]; omega
        · refine ⟨L - 1, b + 1, by omega, by omega, ?_, ?_⟩
          · unfold snake2DFun; split_ifs <;> ext <;> push_cast <;> omega
          · unfold snakeIdx
            have hodd : (b + 1) % 2 = 1 := by omega
            simp [hbeven, hodd, Nat.add_mul]; omega
      · by_cases ha0 : 0 < a
        · refine ⟨a - 1, b, by omega, by omega, ?_, ?_⟩
          · unfold snake2DFun; split_ifs <;> ext <;> push_cast <;> omega
          · unfold snakeIdx; simp [hbeven]; omega
        · refine ⟨0, b + 1, by omega, by omega, ?_, ?_⟩
          · unfold snake2DFun; split_ifs <;> ext <;> push_cast <;> omega
          · unfold snakeIdx
            have hev : (b + 1) % 2 = 0 := by omega
            simp [hbeven, hev, Nat.add_mul]; omega

private theorem snake2D_reaches_corner {r : ℕ} :
    ∀ (rem a b : ℕ), a < 2 * r + 1 → b < 2 * r + 1 →
      snakeIdx (2 * r + 1) a b + rem = (2 * r + 1) ^ 2 - 1 →
      (snake2DFun (2 * r + 1))^[rem] ((a : ℤ), (b : ℤ)) = ((2 * r : ℤ), (2 * r : ℤ)) := by
  intro rem
  induction rem with
  | zero =>
    intro a b ha hb hidx
    set L := 2 * r + 1
    have hL2 : 1 ≤ L ^ 2 := Nat.one_le_pow 2 L (by omega)
    have hlast : a = 2 * r ∧ b = 2 * r := by
      unfold snakeIdx at hidx
      have hb_le : b * L ≤ (L - 1) * L := Nat.mul_le_mul_right L (by omega)
      have hb_eq : b = 2 * r := by
        by_contra hne
        have hblt : b ≤ L - 2 := by omega
        have h1 : b * L ≤ (L - 2) * L := Nat.mul_le_mul_right L hblt
        have h2 : (L - 2) * L + L < L * L := by
          zify [show 2 ≤ L by omega]; nlinarith
        rw [sq] at hidx
        split_ifs at hidx <;> omega
      subst hb_eq
      have hev : (2 * r) % 2 = 0 := by omega
      simp only [hev, ite_true, add_zero] at hidx
      have hmul : 2 * r * L + 2 * r + 1 = L ^ 2 := by
        dsimp only [L]; ring
      omega
    simp [hlast.1, hlast.2]
  | succ rem ih =>
    intro a b ha hb hidx
    have hL2 : 1 ≤ (2 * r + 1) ^ 2 := Nat.one_le_pow 2 (2 * r + 1) (by omega)
    have hlt : snakeIdx (2 * r + 1) a b + 1 < (2 * r + 1) ^ 2 := by omega
    obtain ⟨a', b', ha', hb', hstep, hidx'⟩ := snake2D_step_idx ha hb hlt
    rw [Function.iterate_succ_apply, hstep]
    exact ih a' b' ha' hb' (by omega)

/-- Lift `snake2DFun (2 * r + 1)` to `ℤ^8`, acting on coordinates `6, 7` and fixing `0..5`. -/
def snake8Odd (r : ℕ) : Equiv.Perm (Fin 8 → ℤ) where
  toFun x j :=
    if j = 6 then (snake2DFun (2 * r + 1) (x 6, x 7)).1
    else if j = 7 then (snake2DFun (2 * r + 1) (x 6, x 7)).2
    else x j
  invFun x j :=
    if j = 6 then (snake2DInv (2 * r + 1) (x 6, x 7)).1
    else if j = 7 then (snake2DInv (2 * r + 1) (x 6, x 7)).2
    else x j
  left_inv x := by
    funext j
    have h67 : ((if (6 : Fin 8) = 6 then (snake2DFun (2 * r + 1) (x 6, x 7)).1 else
          if (6 : Fin 8) = 7 then (snake2DFun (2 * r + 1) (x 6, x 7)).2 else x 6),
        (if (7 : Fin 8) = 6 then (snake2DFun (2 * r + 1) (x 6, x 7)).1 else
          if (7 : Fin 8) = 7 then (snake2DFun (2 * r + 1) (x 6, x 7)).2 else x 7)) =
        snake2DFun (2 * r + 1) (x 6, x 7) := by simp
    dsimp only
    rw [h67, snake2D_left_inv]
    split_ifs with h6 h7
    · subst h6; rfl
    · subst h7; rfl
    · rfl
  right_inv x := by
    funext j
    have h67 : ((if (6 : Fin 8) = 6 then (snake2DInv (2 * r + 1) (x 6, x 7)).1 else
          if (6 : Fin 8) = 7 then (snake2DInv (2 * r + 1) (x 6, x 7)).2 else x 6),
        (if (7 : Fin 8) = 6 then (snake2DInv (2 * r + 1) (x 6, x 7)).1 else
          if (7 : Fin 8) = 7 then (snake2DInv (2 * r + 1) (x 6, x 7)).2 else x 7)) =
        snake2DInv (2 * r + 1) (x 6, x 7) := by simp
    dsimp only
    rw [h67, snake2D_right_inv]
    split_ifs with h6 h7
    · subst h6; rfl
    · subst h7; rfl
    · rfl

theorem snake8Odd_local (r : ℕ) : Local (snake8Odd r) := by
  intro x j
  have h := snake2D_local (2 * r + 1) (x 6, x 7)
  dsimp only [snake8Odd, Equiv.coe_fn_mk]
  split_ifs with h6 h7
  · subst h6; exact h.1
  · subst h7; exact h.2
  · simp

private theorem snake8Odd_iter (r k : ℕ) (x : Fin 8 → ℤ) :
    (((snake8Odd r)^[k] x) 6, ((snake8Odd r)^[k] x) 7) =
      (snake2DFun (2 * r + 1))^[k] (x 6, x 7) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ← ih]
    simp [snake8Odd]

theorem snake8Odd_evacuatesForever (r : ℕ) :
    EvacuatesForever (snake8Odd r) (box 8 (2 * r + 1)) ((2 * r + 1) ^ 2) := by
  intro x hx
  simp only [box, Fintype.mem_piFinset, Finset.mem_Ico] at hx
  set L := 2 * r + 1
  have hx6 := hx 6
  have hx7 := hx 7
  let a : ℕ := (x 6).toNat
  let b : ℕ := (x 7).toNat
  have ha_eq : (a : ℤ) = x 6 := Int.toNat_of_nonneg hx6.1
  have hb_eq : (b : ℤ) = x 7 := Int.toNat_of_nonneg hx7.1
  have ha : a < L := by omega
  have hb : b < L := by omega
  have hidx_le : snakeIdx L a b ≤ L ^ 2 - 1 := by
    unfold snakeIdx
    have h1 : b * L ≤ (L - 1) * L := Nat.mul_le_mul_right L (by omega)
    have h2 : (L - 1) * L + (L - 1) + 1 = L ^ 2 := by
      rw [sq]; zify [show 1 ≤ L by omega]; ring
    split_ifs <;> omega
  let rem : ℕ := L ^ 2 - 1 - snakeIdx L a b
  have hrem_eq : snakeIdx L a b + rem = L ^ 2 - 1 := by omega
  have hreach := snake2D_reaches_corner (r := r) rem a b ha hb hrem_eq
  rw [ha_eq, hb_eq] at hreach
  have hL2 : 1 ≤ L ^ 2 := Nat.one_le_pow 2 L (by omega)
  refine ⟨rem + 1, by omega, by omega, fun k hk hmem => ?_⟩
  simp only [box, Fintype.mem_piFinset, Finset.mem_Ico] at hmem
  have h6lt := (hmem 6).2
  have hpair : (((snake8Odd r)^[k] x) 6, ((snake8Odd r)^[k] x) 7) =
      ((2 * r : ℤ) + ((k - rem : ℕ) : ℤ), (2 * r : ℤ)) := by
    rw [snake8Odd_iter]
    have hk_eq : k = (k - rem) + rem := by omega
    conv_lhs => rw [hk_eq]
    rw [Function.iterate_add_apply, hreach, snake2D_exit_iter]
  have h6eq : ((snake8Odd r)^[k] x) 6 = (2 * r : ℤ) + ((k - rem : ℕ) : ℤ) :=
    congrArg Prod.fst hpair
  omega

theorem snake8Odd_crossCount (r : ℕ) :
    crossCount (snake8Odd r) (box 8 (2 * r + 1)) = (2 * r + 1) ^ 6 ∧
      (unclosableSet (snake8Odd r) (box 8 (2 * r + 1))).card = (2 * r + 1) ^ 6 := by
  set L := 2 * r + 1
  have hu_ge : L ^ 6 ≤ (unclosableSet (snake8Odd r) (box 8 L)).card := by
    have h := evacuateForever_card_le_unclosable_mul (snake8Odd r) (box 8 L) (L ^ 2)
      (snake8Odd_evacuatesForever r)
    rw [card_box] at h
    have hmul : L ^ 6 * L ^ 2 ≤ (unclosableSet (snake8Odd r) (box 8 L)).card * L ^ 2 := by
      simpa [show L ^ 6 * L ^ 2 = L ^ 8 by ring] using h
    exact Nat.le_of_mul_le_mul_right hmul (pow_pos (by omega) 2)
  have hcc_le : crossCount (snake8Odd r) (box 8 L) ≤ L ^ 6 := by
    rw [crossCount_eq]
    let face : Finset (Fin 8 → ℤ) := Fintype.piFinset fun j =>
      if j = 6 ∨ j = 7 then ({(2 * r : ℤ)} : Finset ℤ) else Finset.Ico (0 : ℤ) L
    have hsub : ((box 8 L).filter fun x => snake8Odd r x ∉ box 8 L) ⊆ face := by
      intro x hx
      obtain ⟨hxQ, hout⟩ := Finset.mem_filter.mp hx
      simp only [box, Fintype.mem_piFinset, Finset.mem_Ico] at hxQ
      have h67 : x 6 = (2 * r : ℤ) ∧ x 7 = (2 * r : ℤ) := by
        by_contra hne
        apply hout
        simp only [box, Fintype.mem_piFinset, Finset.mem_Ico]
        intro j
        have hx6 := hxQ 6
        have hx7 := hxQ 7
        dsimp only [snake8Odd, Equiv.coe_fn_mk]
        split_ifs with h6 h7
        · unfold snake2DFun; split_ifs <;> dsimp only <;> omega
        · unfold snake2DFun; split_ifs <;> dsimp only <;> omega
        · exact hxQ j
      simp only [face, Fintype.mem_piFinset]
      intro j
      split_ifs with hj
      · rcases hj with rfl | rfl <;> simp [h67.1, h67.2]
      · simp only [Finset.mem_Ico]
        exact hxQ j
    have hface : face.card = L ^ 6 := by
      simp [face, Fintype.card_piFinset, Fin.prod_univ_eight, Int.card_Ico]; ring
    exact (Finset.card_le_card hsub).trans hface.le
  have hu_le := card_unclosableSet_le (snake8Odd r) (box 8 L)
  exact ⟨le_antisymm hcc_le (hu_ge.trans hu_le), le_antisymm (hu_le.trans hcc_le) hu_ge⟩

def snakeRadius (n : ℕ) : ℕ := Nat.floor ((n : ℝ) ^ ((3 : ℝ) / 8))
def snakeSide (n : ℕ) : ℕ := 2 * snakeRadius n + 1

/-- **COUNTEREXAMPLE CHECK 3 (Sharpness of `T_n ≤ C * r_n` in Theorem 2):**
in `d = 7` (`ℤ^8`), the family `Q_n = box 8 (2 * r_n + 1)` with `snake8Odd (r_n)` satisfies
EVERY hypothesis of `nine_fourths_fat_dim_ge_three` INCLUDING `UniformlyFat 1` (`β = 1`),
`W_n ≍ n^3`, `V_n ≍ n^(9/4)`, `log T_n / log n → 3/4`, yet `d = 7 ≠ 3` and `T_n ≤ C * r_n`
fails for EVERY `C : ℝ` (since `T_n / r_n ≥ 4 * r_n → ∞`). -/
theorem snake_dim7_family_not_fast :
    let Q : ℕ → Finset (Fin 8 → ℤ) := fun n => box 8 (snakeSide n)
    let σ : ℕ → Equiv.Perm (Fin 8 → ℤ) := fun n => snake8Odd (snakeRadius n)
    let T : ℕ → ℕ := fun n => (snakeSide n) ^ 2
    let V : ℕ → ℕ := fun n => (unclosableSet (σ n) (Q n)).card
    let x : ℕ → Fin 8 → ℤ := fun n _ => (snakeRadius n : ℤ)
    let r := snakeRadius
    (∀ n, Local (σ n)) ∧
      (∀ n, EvacuatesForever (σ n) (Q n) (T n)) ∧
      (∀ n, V n = crossCount (σ n) (Q n) ∧ V n * T n = (Q n).card) ∧
      UniformlyFat 1 Q x r ∧
      (∀ᶠ n : ℕ in atTop, 1 * (n : ℝ) ^ (3 : ℝ) ≤ ((Q n).card : ℝ) ∧
        ((Q n).card : ℝ) ≤ 6561 * (n : ℝ) ^ (3 : ℝ)) ∧
      (∀ᶠ n : ℕ in atTop, 1 * (n : ℝ) ^ ((9 : ℝ) / 4) ≤ (V n : ℝ) ∧
        (V n : ℝ) ≤ 729 * (n : ℝ) ^ ((9 : ℝ) / 4)) ∧
      Tendsto (fun n : ℕ => Real.log (T n : ℝ) / Real.log (n : ℝ)) atTop (𝓝 ((3 : ℝ) / 4)) ∧
      (∀ C : ℝ, ¬ (∀ᶠ n : ℕ in atTop, (T n : ℝ) ≤ C * (r n : ℝ))) := by
  intro Q σ T V x r
  have hside_bounds : ∀ n : ℕ, 1 ≤ n →
      (n : ℝ) ^ ((3 : ℝ) / 8) ≤ (snakeSide n : ℝ) ∧
        (snakeSide n : ℝ) ≤ 3 * (n : ℝ) ^ ((3 : ℝ) / 8) := by
    intro n hn
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hpow1 : (1 : ℝ) ≤ (n : ℝ) ^ ((3 : ℝ) / 8) := Real.one_le_rpow hn1 (by norm_num)
    have hfl_le : (snakeRadius n : ℝ) ≤ (n : ℝ) ^ ((3 : ℝ) / 8) := Nat.floor_le (by linarith)
    have hfl_lt : (n : ℝ) ^ ((3 : ℝ) / 8) < (snakeRadius n : ℝ) + 1 := Nat.lt_floor_add_one _
    have hsideR : (snakeSide n : ℝ) = 2 * (snakeRadius n : ℝ) + 1 := by
      unfold snakeSide; push_cast; ring
    have hrnn : (0 : ℝ) ≤ (snakeRadius n : ℝ) := Nat.cast_nonneg _
    rw [hsideR]
    exact ⟨by linarith, by linarith⟩
  have hW : ∀ᶠ n : ℕ in atTop, 1 * (n : ℝ) ^ (3 : ℝ) ≤ ((Q n).card : ℝ) ∧
      ((Q n).card : ℝ) ≤ 6561 * (n : ℝ) ^ (3 : ℝ) := by
    filter_upwards [eventually_ge_atTop 1] with n hn
    obtain ⟨hlo, hhi⟩ := hside_bounds n hn
    have hn0 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    have hpow8 : ((n : ℝ) ^ ((3 : ℝ) / 8)) ^ 8 = (n : ℝ) ^ (3 : ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hn0]; norm_num
    change 1 * (n : ℝ) ^ (3 : ℝ) ≤ ((box 8 (snakeSide n)).card : ℝ) ∧
      ((box 8 (snakeSide n)).card : ℝ) ≤ 6561 * (n : ℝ) ^ (3 : ℝ)
    rw [card_box]
    push_cast
    constructor
    · rw [one_mul, ← hpow8]
      exact pow_le_pow_left₀ (Real.rpow_nonneg hn0 _) hlo 8
    · have := pow_le_pow_left₀ (Nat.cast_nonneg _) hhi 8
      rw [mul_pow, hpow8, show (3 : ℝ) ^ 8 = 6561 by norm_num] at this
      exact this
  have hV : ∀ᶠ n : ℕ in atTop, 1 * (n : ℝ) ^ ((9 : ℝ) / 4) ≤ (V n : ℝ) ∧
      (V n : ℝ) ≤ 729 * (n : ℝ) ^ ((9 : ℝ) / 4) := by
    filter_upwards [eventually_ge_atTop 1] with n hn
    obtain ⟨hlo, hhi⟩ := hside_bounds n hn
    have hn0 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    have hpow6 : ((n : ℝ) ^ ((3 : ℝ) / 8)) ^ 6 = (n : ℝ) ^ ((9 : ℝ) / 4) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hn0]; norm_num
    have hcc := snake8Odd_crossCount (snakeRadius n)
    have hVeq : V n = (snakeSide n) ^ 6 := hcc.2
    rw [hVeq]
    push_cast
    constructor
    · rw [one_mul, ← hpow6]
      exact pow_le_pow_left₀ (Real.rpow_nonneg hn0 _) hlo 6
    · have := pow_le_pow_left₀ (Nat.cast_nonneg _) hhi 6
      rw [mul_pow, hpow6] at this
      norm_num at this
      exact this
  have hT : Tendsto (fun n : ℕ => Real.log (T n : ℝ) / Real.log (n : ℝ)) atTop (𝓝 ((3 : ℝ) / 4)) := by
    refine tendsto_log_div_log_of_theta (c := 1) (C := 9) zero_lt_one (by norm_num) ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    obtain ⟨hlo, hhi⟩ := hside_bounds n hn
    have hn0 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    have hpow2 : ((n : ℝ) ^ ((3 : ℝ) / 8)) ^ 2 = (n : ℝ) ^ ((3 : ℝ) / 4) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hn0]; norm_num
    change 1 * (n : ℝ) ^ ((3 : ℝ) / 4) ≤ (((snakeSide n) ^ 2 : ℕ) : ℝ) ∧
      (((snakeSide n) ^ 2 : ℕ) : ℝ) ≤ 9 * (n : ℝ) ^ ((3 : ℝ) / 4)
    push_cast
    constructor
    · rw [one_mul, ← hpow2]
      exact pow_le_pow_left₀ (Real.rpow_nonneg hn0 _) hlo 2
    · have := pow_le_pow_left₀ (Nat.cast_nonneg _) hhi 2
      rw [mul_pow, hpow2] at this
      norm_num at this
      exact this
  refine ⟨fun n => snake8Odd_local (snakeRadius n),
    fun n => snake8Odd_evacuatesForever (snakeRadius n),
    fun n => ?_, Eventually.of_forall fun n => box_odd_isFat 8 (snakeRadius n),
    hW, hV, hT, fun C hopt => ?_⟩
  · have hcc := snake8Odd_crossCount (snakeRadius n)
    refine ⟨?_, ?_⟩
    · dsimp only [V, σ, Q, snakeSide]
      rw [hcc.1, hcc.2]
    · dsimp only [V, σ, Q, T, snakeSide]
      rw [hcc.2, card_box]; ring
  · obtain ⟨B, hB⟩ := exists_nat_gt (max C 1)
    have hlarge : ∀ᶠ n : ℕ in atTop, B ≤ snakeRadius n := by
      filter_upwards [eventually_ge_atTop (max 1 (B ^ 3))] with n hn
      have hn1 : 1 ≤ n := le_trans (le_max_left _ _) hn
      have hnB : B ^ 3 ≤ n := le_trans (le_max_right _ _) hn
      apply Nat.le_floor
      have hB3R : (B : ℝ) ^ 3 ≤ (n : ℝ) := by exact_mod_cast hnB
      have hBnn : (0 : ℝ) ≤ (B : ℝ) := Nat.cast_nonneg B
      have h1 : (B : ℝ) ≤ ((B : ℝ) ^ 3) ^ ((3 : ℝ) / 8) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hBnn]
        norm_num
        rcases Nat.eq_zero_or_pos B with rfl | hBp
        · simp
        · have hB1 : (1 : ℝ) ≤ (B : ℝ) := by exact_mod_cast hBp
          calc (B : ℝ) = (B : ℝ) ^ (1 : ℝ) := (Real.rpow_one _).symm
            _ ≤ (B : ℝ) ^ ((9 : ℝ) / 8) := Real.rpow_le_rpow_of_exponent_le hB1 (by norm_num)
      exact h1.trans (Real.rpow_le_rpow (by positivity) hB3R (by norm_num))
    obtain ⟨n, hon, hBn⟩ := (hopt.and hlarge).exists
    have hB1 : (1 : ℝ) < (B : ℝ) := lt_of_le_of_lt (le_max_right _ _) hB
    have hBC : C < (B : ℝ) := lt_of_le_of_lt (le_max_left _ _) hB
    have hrB : (B : ℝ) ≤ (snakeRadius n : ℝ) := by exact_mod_cast hBn
    have hrpos : (0 : ℝ) < (snakeRadius n : ℝ) := by linarith
    have hTge : 4 * (snakeRadius n : ℝ) * (snakeRadius n : ℝ) ≤ (T n : ℝ) := by
      change 4 * (snakeRadius n : ℝ) * (snakeRadius n : ℝ) ≤ (((2 * snakeRadius n + 1) ^ 2 : ℕ) : ℝ)
      push_cast; nlinarith
    have hmul : 4 * (snakeRadius n : ℝ) ≤ C := by
      have : (4 * (snakeRadius n : ℝ)) * (snakeRadius n : ℝ) ≤ C * (snakeRadius n : ℝ) :=
        hTge.trans hon
      exact le_of_mul_le_mul_right this hrpos
    linarith

end Counterexamples

#print axioms Unification.RecordDimension.Packing.local_evacuate_ball_time_ge
#print axioms Unification.RecordDimension.Fat.box_isFat
#print axioms Unification.RecordDimension.Fat.fat_local_card_le_time_pow
#print axioms Unification.RecordDimension.Fat.fat_thrifty_packing_le
#print axioms Unification.RecordDimension.Fat.inscribed_ball_time_pow_le
#print axioms Unification.RecordDimension.Fat.fat_local_time_liminf
#print axioms Unification.RecordDimension.Fat.fat_thrifty_dim_ge
#print axioms Unification.RecordDimension.Fat.nine_fourths_fat_dim_ge_three
#print axioms Unification.RecordDimension.Fat.nine_fourths_fat_packing_exponent
#print axioms Unification.RecordDimension.Fat.fat_optimal_time_tendsto
#print axioms Unification.RecordDimension.Fat.fat_optimal_dim_eq
#print axioms Unification.RecordDimension.Fat.nine_fourths_fat_dim_eq_three
#print axioms Unification.RecordDimension.Fat.lShapeFamily_witness
#print axioms Unification.RecordDimension.Fat.thin_slab_not_uniformly_fat
#print axioms Unification.RecordDimension.Fat.rect_dim1_family_not_uniformly_fat
#print axioms Unification.RecordDimension.Fat.snake_dim7_family_not_fast

end

end Unification.RecordDimension.Fat
