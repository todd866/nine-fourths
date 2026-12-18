-- SPDX-License-Identifier: Apache-2.0
-- Adapted to the local network namespace and list estimates.
import Unification.OmegaNetworks.CompressInstall

/-!
# Separating the cost of addresses, controls and payloads

The long-address cost is charged per host. Retaining enough blocks at
the end pays for this cost from the occurrence budget. Short records
may use a fixed power of the grouping size, with a polylogarithmic
factor. The exponent on the terminal payload and the exterior can be
arbitrarily small.
-/

noncomputable section
namespace Unification.OmegaNetworks.Compression.Rounds

open Filter
variable {δ : ℝ} {p : Design δ} {R : ℕ}

/-- Raw cost before absorbing fixed constants and logarithmic factors. -/
def Levels.expense (v : Levels p R) (h : ℝ) (m e q : ℕ) : ℝ :=
  ((p.overhead ^ v.j * v.allocation m : ℕ) : ℝ) *
    ((2 : ℝ) ^ (q * v.group) + h ^ R / (2 : ℝ) ^ v.remaining) +
    v.finalBudget m + (v.batch * e : ℕ)

theorem Levels.expense_le {v : Levels p R} {n T₀ m e q : ℕ} {a b ξ : ℝ}
    (ha : 0 ≤ a) (ok : v.Suits n T₀ a b ξ) :
    let h : ℝ := Nat.clog 2 n
    v.expense h m e q ≤ ((2 : ℝ) ^ (2 * p.groupRate * q) + 1) * v.work m e h a (p.groupRate * q) := by
  let h : ℝ := Nat.clog 2 n
  let A : ℝ := (2 : ℝ) ^ (2 * p.groupRate * q) + 1
  have hpos : 0 < h := zero_lt_one.trans ok.2.1
  have hh : 1 ≤ h := ok.2.1.le
  have hA : 1 ≤ A := le_add_of_nonneg_left (by positivity : 0 ≤ (2 : ℝ) ^ (2 * p.groupRate * q))
  have hheight : h ≤ (2 : ℝ) ^ v.height := ok.2.2.1
  have hgroup : (2 : ℝ) ^ v.group ≤ 2 ^ (2 * p.groupRate) * h ^ (p.groupRate * a) := by
    rcases ok with ⟨_, _, _, _, _, _, _, _, _, _, _, hg, _⟩
    exact hg
  have long : h ^ R / (2 : ℝ) ^ v.remaining ≤ 1 := by
    apply (div_le_one (by positivity)).2
    unfold Levels.remaining
    rw [mul_comm R, pow_mul]
    exact pow_le_pow_left₀ hpos.le hheight _
  have short : (2 : ℝ) ^ (q * v.group) ≤ (2 : ℝ) ^ (2 * p.groupRate * q) * h ^ ((p.groupRate * q : ℕ) * a) := calc
    _ = ((2 : ℝ) ^ v.group) ^ q := by rw [mul_comm, pow_mul]
    _ ≤ ((2 : ℝ) ^ (2 * p.groupRate) * h ^ (p.groupRate * a)) ^ q :=
      pow_le_pow_left₀ (by positivity) hgroup _
    _ = _ := by
      rw [mul_pow, ← pow_mul, ← Real.rpow_mul_natCast hpos.le]
      congr 1
      push_cast
      ring_nf
  have scale : 1 ≤ h ^ ((p.groupRate * q : ℕ) * a) := Real.one_le_rpow hh (by positivity)
  have controls : (2 : ℝ) ^ (q * v.group) + h ^ R / (2 : ℝ) ^ v.remaining ≤ A * h ^ ((p.groupRate * q : ℕ) * a) := by
    unfold A
    rw [add_mul, one_mul]
    exact add_le_add short (long.trans scale)
  let N : ℝ := ((p.overhead ^ v.j * v.allocation m : ℕ) : ℝ)
  have hctrl :
      N * ((2 : ℝ) ^ (q * v.group) + h ^ R / (2 : ℝ) ^ v.remaining) ≤
        A * (N * h ^ ((p.groupRate * q : ℕ) * a)) :=
    (mul_le_mul_of_nonneg_left controls (by unfold N; positivity)).trans_eq (by ring)
  change N * _ + v.finalBudget m + (v.batch * e : ℕ) ≤
    A * (N * h ^ ((p.groupRate * q : ℕ) * a) + v.finalBudget m + (v.batch * e : ℕ))
  have hfinal : 0 ≤ v.finalBudget m := by unfold Levels.finalBudget; positivity
  calc
    _ ≤ A * (N * h ^ ((p.groupRate * q : ℕ) * a)) + A * v.finalBudget m + A * (v.batch * e : ℕ) :=
      add_le_add (add_le_add hctrl (le_mul_of_one_le_left hfinal hA))
        (le_mul_of_one_le_left (by positivity) hA)
    _ = _ := by ring

end Unification.OmegaNetworks.Compression.Rounds
end

/-!
# Absorbing the implementation overhead

The logarithmic slack pays for fixed factors and powers of the logarithm
of the height. The vocabulary budget accommodates any fixed polynomial
in the height.
-/

noncomputable section
namespace Unification.OmegaNetworks.Compression.Rounds

open Filter

theorem dictionary_dominates (C s : ℕ) :
    ∀ᶠ n : ℕ in atTop, C * (Nat.clog 2 n) ^ s ≤ Shaving.dictionary n := by
  let S := C + s + 1
  have hS := Shaving.tendsto_height.eventually_ge_atTop ((2 : ℕ) ^ S : ℝ)
  filter_upwards [hS] with n hn
  let h := Nat.clog 2 n
  let t := Nat.clog 2 h
  have hh : h ≤ 2 ^ t := Nat.le_pow_clog (by decide : 1 < 2) _
  have ht : S ≤ t := by
    apply (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
    exact (show (2 : ℕ) ^ S ≤ h by exact_mod_cast hn).trans hh
  have hC : C ≤ (2 : ℕ) ^ t := by
    exact (show C ≤ S by unfold S; omega).trans (ht.trans Nat.lt_two_pow_self.le)
  calc
    _ ≤ (2 : ℕ) ^ t * ((2 : ℕ) ^ t) ^ s := Nat.mul_le_mul hC (Nat.pow_le_pow_left hh _)
    _ = (2 : ℕ) ^ (t * (s + 1)) := by rw [pow_mul, pow_succ']
    _ ≤ _ := by
      apply Nat.pow_le_pow_right (by decide)
      change t * (s + 1) ≤ t ^ 2
      rw [pow_two]
      exact Nat.mul_le_mul_left _ (by unfold S at ht; omega)

variable {δ : ℝ} {p : Design δ} {R T₀ : ℕ}
theorem Levels.installed_of_expense {a b ξ : ℝ} (ha : 0 < a) (hδ : 0 < δ)
    (C : ℝ) (r q B s : ℕ) :
    ∀ᶠ n : ℕ in atTop, ∀ (v : Levels p R) (m : ℕ),
      v.Suits n T₀ a b ξ →
      ∀ (K : Type) [Field K] (x y : Wire) (k : Val x → Val y → K),
      let h : ℝ := Nat.clog 2 n
      let σ := a * δ / 12
      ∀ I : Installation k v.batch,
        I.labels.card ≤ B * (Nat.clog 2 n) ^ s →
        (I.cost : ℝ) ≤ |C| * (Real.log h) ^ r * h ^ σ * v.expense h m (wd x + wd y) q →
        (I.u : ℝ) ≤ |C| * (Real.log h) ^ r * h ^ σ * (p.D * (v.finalWidth : ℝ)) →
        v.Installed n m (p.groupRate * q) a k := by
  let A : ℝ := (2 : ℝ) ^ (2 * p.groupRate * q) + 1
  let σ := a * δ / 12
  have hσ : 0 < σ := by unfold σ; positivity
  have ht := Shaving.tendsto_height
  filter_upwards [dictionary_dominates B s,
    ht.eventually (Shaving.polylog_le (|C| * A) r hσ),
    ht.eventually (Shaving.polylog_le |C| r hσ)] with n hd hc hu v m hv K _ x y k
  dsimp only
  intro I hb hcost harity
  let h : ℝ := Nat.clog 2 n
  let e := wd x + wd y
  have hh : 1 < h := hv.2.1
  have hpos : 0 < h := zero_lt_one.trans hh
  have hlog := (Real.log_pos hh).le
  have hwork : 0 ≤ v.work m e h a (p.groupRate * q) := by
    unfold Levels.work Levels.finalBudget
    positivity
  have hw : 0 ≤ (p.D : ℝ) * v.finalWidth := by positivity
  have he := v.expense_le (q:=q) (m:=m) (e:=e) ha.le hv
  change v.expense h m e q ≤ A * _ at he
  have hsc : h ^ σ * h ^ σ = h ^ (a * δ / 6) := by
    rw [← Real.rpow_add hpos]
    congr 1
    unfold σ
    ring
  refine ⟨I, hb.trans hd, ?_, ?_⟩
  · calc
      _ ≤ _ := hcost
      _ ≤ |C| * (Real.log h) ^ r * h ^ σ * (A * v.work m e h a (p.groupRate * q)) :=
        mul_le_mul_of_nonneg_left he (by positivity)
      _ = ((|C| * A) * (Real.log h) ^ r) * h ^ σ * v.work m e h a (p.groupRate * q) := by ring
      _ ≤ h ^ σ * h ^ σ * v.work m e h a (p.groupRate * q) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hc (by positivity)) hwork
      _ = _ := by rw [hsc]
  · calc
      _ ≤ _ := harity
      _ ≤ h ^ σ * h ^ σ * (p.D * (v.finalWidth : ℝ)) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hu (by positivity)) hw
      _ = _ := by rw [hsc]

end Unification.OmegaNetworks.Compression.Rounds
end

/-! # The overhead of summing the rounds -/

noncomputable section
namespace Unification.OmegaNetworks.Compression.Rounds

open Filter
variable {δ : ℝ} {p : Design δ} {R n T₀ : ℕ} {a b ξ : ℝ} {v : Levels p R}

theorem Levels.Suits.rounds_pow (ok : v.Suits n T₀ a b ξ) (ha : a ≤ 1) :
    2 ^ v.j ≤ (Nat.clog 2 n) ^ 2 := by
  let h : ℝ := Nat.clog 2 n
  have hh : 1 ≤ h := ok.2.1.le
  have hD : 1 ≤ (p.D : ℝ) := by have := p.large; exact_mod_cast (show 1 ≤ p.D by omega)
  obtain ⟨_, _, _, _, _, _, _, _, hw, _, _, _, _⟩ := ok
  have hj : (2 : ℝ) ^ v.j ≤ h ^ 2 := calc
    _ ≤ (2 : ℝ) ^ (p.gain * v.j) := pow_le_pow_right₀ (by norm_num)
      (Nat.le_mul_of_pos_left _ p.gain_pos)
    _ ≤ (p.D : ℝ) * (2 : ℝ) ^ (p.gain * v.j) := le_mul_of_one_le_left (by positivity) hD
    _ ≤ h ^ (2 * a) := hw
    _ ≤ h ^ (2 : ℝ) := Real.rpow_le_rpow_of_exponent_le hh (by linarith)
    _ = _ := Real.rpow_two h
  unfold h at hj
  exact_mod_cast hj

theorem Levels.Suits.rounds_log (ok : v.Suits n T₀ a b ξ) (ha : a ≤ 1) :
    (v.j : ℝ) ≤ 2 / (Real.log 2) * Real.log (Nat.clog 2 n) := by
  have hp : (2 : ℝ) ^ v.j ≤ (Nat.clog 2 n : ℝ) ^ 2 := by exact_mod_cast ok.rounds_pow ha
  have hl := Real.log_le_log (by positivity) hp
  rw [Real.log_pow, Real.log_pow, Nat.cast_ofNat] at hl
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  rw [div_mul_eq_mul_div, le_div_iff₀ hlog]
  exact hl

/-- The total cost allows one estimate per round and two more for the
initial and terminal stages. The vocabulary counts include the terminal
evaluator. All eventual bounds are uniform in the working field. -/
theorem Levels.installed_of_round_budget (ha : 0 < a) (ha' : a ≤ 1) (hδ : 0 < δ)
    (C : ℝ) (r q B s : ℕ) :
    ∀ᶠ n : ℕ in atTop, ∀ (v : Levels p R) (m : ℕ),
      v.Suits n T₀ a b ξ →
      ∀ (K : Type) [Field K] (x y : Wire) (k : Val x → Val y → K),
      let h : ℝ := Nat.clog 2 n
      let σ := a * δ / 12
      ∀ I : Installation k v.batch,
        I.labels.card ≤ (v.j + 1) * (B * (Nat.clog 2 n) ^ s) →
        (I.cost : ℝ) ≤ (v.j + 2) * (|C| * (Real.log h) ^ r * h ^ σ * v.expense h m (wd x + wd y) q) →
        (I.u : ℝ) ≤ (v.j + 2) * (|C| * (Real.log h) ^ r * h ^ σ * (p.D * (v.finalWidth : ℝ))) →
        v.Installed n m (p.groupRate * q) a k := by
  let J : ℝ := 2 / (Real.log 2) + 2
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hJ : 0 ≤ J := by unfold J; positivity
  have h := (Real.tendsto_log_atTop.comp Shaving.tendsto_height).eventually_ge_atTop 1
  filter_upwards [h, Levels.installed_of_expense (p:=p) (R:=R) (T₀:=T₀)
    (b:=b) (ξ:=ξ) ha hδ (J*|C|) (r + 1) q B (s + 2)] with n hn go v m ok K _ x y k
  dsimp only
  intro I keys size arity
  let h : ℝ := Nat.clog 2 n
  let σ := a * δ / 12
  have hh : 0 < h := zero_lt_one.trans ok.2.1
  change 1 ≤ Real.log h at hn
  have hlogh : 0 ≤ Real.log h := zero_le_one.trans hn
  have hs : (v.j : ℝ) + 2 ≤ J * Real.log h := by
    have ht := ok.rounds_log ha'
    have htwo := mul_le_mul_of_nonneg_left hn (by norm_num : (0 : ℝ) ≤ 2)
    unfold J
    rw [add_mul]
    exact add_le_add ht (by simpa only [mul_one] using htwo)
  have hcard : (v.j + 1) * (B * (Nat.clog 2 n) ^ s) ≤ B * (Nat.clog 2 n) ^ (s + 2) := calc
    _ ≤ (Nat.clog 2 n) ^ 2 * (B * (Nat.clog 2 n) ^ s) := Nat.mul_le_mul_right _
      (Nat.lt_two_pow_self.trans_le (ok.rounds_pow ha'))
    _ = _ := by rw [pow_add]; ring
  refine go v m ok K x y k I (keys.trans hcard) ?_ ?_
  · have hexp : 0 ≤ v.expense h m (wd x + wd y) q := by
      unfold Levels.expense Levels.finalBudget
      positivity
    calc
      _ ≤ _ := size
      _ ≤ J * Real.log h * (|C| * (Real.log h) ^ r * h ^ σ * v.expense h m (wd x + wd y) q) :=
        mul_le_mul_of_nonneg_right hs (by positivity)
      _ = _ := by rw [abs_of_nonneg (mul_nonneg hJ (abs_nonneg C)), pow_succ]; ring
  · calc
      _ ≤ _ := arity
      _ ≤ J * Real.log h * (|C| * (Real.log h) ^ r * h ^ σ * (p.D * (v.finalWidth : ℝ))) :=
        mul_le_mul_of_nonneg_right hs (by positivity)
      _ = _ := by rw [abs_of_nonneg (mul_nonneg hJ (abs_nonneg C)), pow_succ]; ring

end Unification.OmegaNetworks.Compression.Rounds
end
