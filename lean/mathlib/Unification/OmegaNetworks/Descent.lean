-- SPDX-License-Identifier: Apache-2.0
-- Adapted to the local network namespace and list estimates.
import Unification.OmegaNetworks.Services
import Unification.OmegaNetworks.Diagonal

/-!
# Batch descent from a compiled network

At exceptional widths, expand every allowed table in two ways. Induction on
the network preserves the sum of the table budgets, including under trace.
The two size bounds then apply at exactly the same widths.
-/

namespace Unification.OmegaNetworks.BatchDescent

variable {F : Type} [Field F] {a b : Wire} {w : ℕ} {C : ℝ}

/-- The one-time length overhead is avoided by padding full sorting
vertices to at least `2^w` records of at least `w` bits. -/
theorem expand {u v m : ℕ} {k : Val a → Val b → F} (hw : 64 ≤ w) (hC : 1 ≤ C)
    (tag : Net F (Tagged.inputs w (word w)) .unit (Tagged.tag F w (word w)) m)
    (hc : (m : ℝ) ≤ C * (2 : ℝ) ^ w * w)
    (hl : ((2 + (Nat.clog 2 w) ^ 3) ^ 2 : ℕ) ≤ C)
    (h : Wide F u (Allowed F w) a b k v) : Service F w C a b k (10 ^ 12 * v) := by
  have table (T : Table F) (ht : Processor.arity T ≤ 3 ∨ T ∈ Allowed F w) :
      Service F w C T.1 T.2.1 T.2.2 (10 ^ 12 * (1 + Processor.arity T)) := by
    rcases ht with ht | ⟨j, b, _, hf, hj, hj', hb, hb', rfl⟩ | ⟨hcheap, hsmall, hD⟩
    · have hk := Net.table (F := F) T.1 T.2.1 T.2.2 ht
      have hu : 3 ≤ 2 ^ (w / 2) := by
        have := Nat.pow_le_pow_right (n := 2) (by decide) (show 2 ≤ w / 2 by omega)
        omega
      have h' : Service F w C T.1 T.2.1 T.2.2 4 :=
        ⟨⟨1, hk, by norm_num; linarith⟩, 1 + Processor.arity T, by omega,
          Wide.table _ _ _ (ht.trans hu) (.inl ht)⟩
      exact h'.mono (by omega) (by linarith)
    · refine (sort_service hf hw hj hj' (by omega) hb' hC tag hc).mono ?_ (by linarith)
      rw [arity_sorter, mul_assoc (10 ^ 12)]
      apply Nat.mul_le_mul_left
      have := Nat.mul_le_mul_left (2 ^ j) hb
      rw [mul_assoc 2]
      omega
    · let n := Processor.arity T
      have hlog : Nat.clog 2 (1 + n) ≤ (Nat.clog 2 w) ^ 3 + 1 := by
        apply (Nat.clog_le_iff_le_pow (by decide)).mpr
        rw [pow_succ]
        have := Nat.two_pow_pos ((Nat.clog 2 w) ^ 3)
        omega
      obtain ⟨v, hv, hnet⟩ := show T ∈ Processor.Cheap F 50000 2 from hcheap
      refine ⟨⟨v, hnet, ?_⟩, 1 + n, by omega, Wide.table _ _ _ hD (.inr hcheap)⟩
      have hv' : v ≤ 10 ^ 12 * (1 + n) * ((2 + (Nat.clog 2 w) ^ 3) ^ 2) := calc
        _ ≤ (1 + n) * 50000 * (1 + Nat.clog 2 (1 + n)) ^ 2 := hv
        _ ≤ _ := by
          rw [mul_comm (1 + n) 50000]
          apply Nat.mul_le_mul
          · exact Nat.mul_le_mul_right _ (by norm_num)
          · exact Nat.pow_le_pow_left (by omega) 2
      rw [mul_comm C]
      exact (Nat.cast_le.mpr hv').trans (by rw [Nat.cast_mul]; gcongr)
  induction h with
  | empty => exact ⟨⟨0, .empty, by simp⟩, 0, Nat.zero_le _, .empty⟩
  | table a b k _ ht => exact table ⟨a, b, k⟩ ht
  | par _ _ ih ig =>
    obtain ⟨⟨v, hv, cv⟩, s, cs, hs⟩ := ih
    obtain ⟨⟨u, hu, cu⟩, t, ct, ht⟩ := ig
    rw [Nat.mul_add]
    exact ⟨⟨v + u, hv.par hu, by rw [Nat.cast_add, Nat.cast_add, mul_add]; exact add_le_add cv cu⟩,
      s + t, Nat.add_le_add cs ct, hs.par ht⟩
  | comp _ _ ih ig =>
    obtain ⟨⟨v, hv, cv⟩, s, cs, hs⟩ := ih
    obtain ⟨⟨u, hu, cu⟩, t, ct, ht⟩ := ig
    rw [Nat.mul_add]
    exact ⟨⟨v + u, hv.comp hu, by rw [Nat.cast_add, Nat.cast_add, mul_add]; exact add_le_add cv cu⟩,
      s + t, Nat.add_le_add cs ct, hs.comp ht⟩
  | trace _ ih =>
    obtain ⟨⟨v, hv, cv⟩, s, cs, hs⟩ := ih
    exact ⟨⟨v, hv.trace, cv⟩, s, cs, hs.trace⟩
  | pre _ hf ih =>
    obtain ⟨⟨v, hv, cv⟩, s, cs, hs⟩ := ih
    exact ⟨⟨v, hv.pre hf, cv⟩, s, cs, hs.pre hf⟩
  | post _ hf ih =>
    obtain ⟨⟨v, hv, cv⟩, s, cs, hs⟩ := ih
    exact ⟨⟨v, hv.post hf, cv⟩, s, cs, hs.post hf⟩

end Unification.OmegaNetworks.BatchDescent

section
/-! # Specialization of a sorting-based descent to exceptional widths -/

namespace Unification.OmegaNetworks.BatchDescent
open Filter

/-- The compiler uses full-length sorting gates on ordinary records and
cheap short tables. Its cost counts every port, including those of sorts. -/
def Compilation (F : Type) [Field F] : Prop :=
  ∃ K : ℕ, ∃ a : ℝ, 0 < a ∧ ∀ κ : ℝ, 0 < κ →
    ∀ᶠ w : ℕ in atTop, ∀ (x y : Wire) (k : Val x → Val y → F) (v M : ℕ),
      Net F x y k v → v + wd x + wd y ≤ M → 2 ^ w ≤ M →
      (M : ℝ) ≤ (2 ^ w : ℕ) ^ (21 / 20 : ℝ) →
      ∃ d u s : ℕ, 1 ≤ d ∧ (d : ℝ) ≤ (2 ^ w : ℕ) ^ κ ∧
        Wide F u (Allowed F w) (copies x d) (copies y d) (power k d) s ∧
        (s : ℝ) ≤ K * d * ((M : ℝ) * (w : ℝ) ^ (-a) + (wd x + wd y : ℕ))

-- Ordinary sorting on a polylogarithmic number of address bits is
-- affordable on the same exceptional sequence as the full-length sorts.
private theorem short_cost {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ w : ℕ in atTop, ((2 + (Nat.clog 2 w) ^ 3) ^ 2 : ℕ) ≤ (w : ℝ) ^ ε := by
  let C := 1 + 1 / Real.log 2
  have h2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hc : 0 < C := by unfold C; positivity
  have hlog := Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hg := (isLittleO_log_rpow_rpow_atTop 6 he).const_mul_left ((2 + C ^ 3) ^ 2)
  filter_upwards [eventually_gt_atTop 1, hlog.eventually_ge_atTop 1,
    tendsto_natCast_atTop_atTop.eventually hg.eventuallyLE] with w hw hp hh
  change 1 ≤ Real.log (w : ℝ) at hp
  have hs : (Nat.clog 2 w : ℝ) ≤ C * Real.log w := by
    have hn : (2 : ℝ) ^ (Nat.clog 2 w).pred ≤ w := by
      exact_mod_cast (Nat.pow_pred_clog_lt_self 2 hw).le
    have hl := Real.log_le_log (by positivity) hn
    rw [Real.log_pow] at hl
    have := (le_div_iff₀ h2).mpr hl
    have heq : (Nat.clog 2 w : ℝ) = (Nat.clog 2 w).pred + 1 := by
      exact_mod_cast (Nat.succ_pred_eq_of_pos (Nat.clog_pos (by decide : 1 < 2) hw)).symm
    rw [heq, show C * Real.log w = Real.log w + Real.log w / Real.log 2 by unfold C; ring]
    linarith
  rw [show (6 : ℝ) = (6 : ℕ) from rfl, Real.rpow_natCast,
    Real.norm_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _)] at hh
  push_cast
  calc
    _ ≤ (2 * (Real.log w) ^ 3 + (C * Real.log w) ^ 3) ^ 2 := by
      have ht : 1 ≤ (Real.log w) ^ 3 := one_le_pow₀ hp
      gcongr; linarith
    _ = (2 + C ^ 3) ^ 2 * (Real.log w) ^ 6 := by ring
    _ ≤ _ := (le_abs_self _).trans hh

private theorem cost {K d M e s v w a : ℝ}
    (hd : 0 ≤ d) (hM : 0 ≤ M) (he : 0 ≤ e) (hw : 1 ≤ w) (ha : 0 < a)
    (hbig : K + 1 ≤ w ^ (a / 16)) (hc : s ≤ K * d * (M * w ^ (-a) + e)) (hv : v ≤ w ^ (a / 16) * s) :
    v + d * e ≤ d * (M * w ^ (-(a / 2)) + e * w ^ (a / 2 / 4)) := by
  have hu : 1 ≤ w ^ (a / 16) := Real.one_le_rpow hw (by linarith)
  have hw' : 0 < w := zero_lt_one.trans_le hw
  let u := w ^ (a / 16)
  let S := d * (M * w ^ (-a) + e)
  have hS : 0 ≤ S := by unfold S; positivity
  have hex : d * e ≤ S := mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (by positivity)) hd
  have hs : s ≤ K * S := by rwa [mul_assoc] at hc
  have hprod : u * u = w ^ (a / 2 / 4) := by unfold u; rw [← Real.rpow_add hw']; congr 1; ring
  have hpow : w ^ (a / 2 / 4) * w ^ (-a) ≤ w ^ (-(a / 2)) := by
    rw [← Real.rpow_add hw']
    exact Real.rpow_le_rpow_of_exponent_le hw (by linarith)
  calc
    _ ≤ u * (K * S) + u * S := add_le_add (hv.trans (by gcongr)) (hex.trans (le_mul_of_one_le_left hS hu))
    _ = u * (K + 1) * S := by ring
    _ ≤ u * u * S := by gcongr
    _ = d * (M * (w ^ (a / 2 / 4) * w ^ (-a)) + e * w ^ (a / 2 / 4)) := by rw [hprod]; unfold S; ring
    _ ≤ _ := by gcongr

/-- A single compiled graph yields both versions of the descent theorem
at the same length and with the same exponent. -/
theorem descent {F : Type} [Field F] (compile : ¬Tagged.Hard F → Compilation F) :
    Diagonal.Descent F (Processor.Cheap F 50000 2) := by
  intro bad
  obtain ⟨K, a, ha, h⟩ := compile bad
  let C := 4 + 10 ^ 12 * K
  refine ⟨C, by unfold C; omega, a / 2, half_pos ha, fun κ hκ => ?_⟩
  have hp : 0 < a / 16 := by linarith
  have large := ((tendsto_rpow_atTop hp).comp tendsto_natCast_atTop_atTop).eventually_ge_atTop ((C : ℝ) + 1)
  refine ((frequent_tags bad hp).and_eventually ((eventually_ge_atTop 64).and
    (large.and ((short_cost hp).and (h κ hκ))))).mono ?_
  rintro w ⟨⟨m, tag, cheap⟩, hw, hlarge, hshort, g⟩
  dsimp only
  intro x y k v M hv hm hn hM
  obtain ⟨d, u, s, hd, hd', network, hs⟩ := g x y k v M hv hm hn hM
  let e := wd x + wd y
  have hw' : 1 ≤ (w : ℝ) := by exact_mod_cast (show 1 ≤ w by omega)
  have hC : 1 ≤ (w : ℝ) ^ (a / 16) := Real.one_le_rpow hw' hp.le
  obtain ⟨⟨r, ht, hr⟩, s', hs', hsnet⟩ := expand hw hC tag cheap hshort network
  have hb : (10 ^ 12 * s : ℕ) ≤ (C : ℝ) * d * ((M : ℝ) * (w : ℝ) ^ (-a) + e) := by
    have hl : (10 : ℝ) ^ 12 * K ≤ C := by unfold C; push_cast; linarith
    rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
    calc
      _ ≤ 10 ^ 12 * ((K : ℝ) * d * ((M : ℝ) * (w : ℝ) ^ (-a) + e)) := by gcongr
      _ = (10 ^ 12 * (K : ℝ)) * d * ((M : ℝ) * (w : ℝ) ^ (-a) + e) := by ring
      _ ≤ _ := by gcongr
  constructor
  · refine ⟨d, r + d * e, hd, hd', ⟨r, ht, rfl⟩, ?_⟩
    rw [Nat.cast_add, Nat.cast_mul]
    exact cost (by positivity) (by positivity) (by positivity) hw' ha hlarge hb hr
  · refine ⟨d, 2 ^ (w / 2), s', hd, hd', arity_cap w, hsnet, ?_⟩
    refine ((Nat.cast_le.mpr hs').trans hb).trans ?_
    gcongr; linarith

end Unification.OmegaNetworks.BatchDescent
end
