-- SPDX-License-Identifier: Apache-2.0
-- Adapted to the local tensor and price definitions.
import Unification.OmegaNetworks.PriceController
import Unification.OmegaNetworks.PricePlan

open Unification.OmegaNetworks.Compression.Rounds

/-! # Uniformly bounded rounds from shared prices and a wide verifier -/

noncomputable section
namespace Unification.OmegaNetworks.Compression.Rounds
open Filter Contraction Levels

abbrev Layer.encoded {F : Type} [Field F] {x y : Wire} (P : Layer F x y) :
    Encoded F x y := ⟨P.snapshot, P.encoding.projected⟩

private theorem factor_le {C D h σ X : ℝ} {r s : ℕ}
    (hc : C ≤ D) (hD : 0 ≤ D) (hl : 1 ≤ Real.log h)
    (hr : r ≤ s) (hh : 0 ≤ h) (hx : 0 ≤ X) :
    C * (Real.log h) ^ r * h ^ σ * X ≤ D * (Real.log h) ^ s * h ^ σ * X :=
  mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right
      (mul_le_mul hc (pow_le_pow_right₀ hl hr) (by positivity) hD)
      (Real.rpow_nonneg hh _)) hx

set_option maxHeartbeats 4000000 in
/-- Shared pricing and a wide tagged verifier supply uniformly bounded
rounds at every eligible choice of levels. -/
theorem boundedRounds_of_shared_price {k : Type} [Field k] [Finite k]
    (sync : Unification.OmegaNetworks.Compression.Prices.SharedPrice (AlgebraicClosure k))
    (tag : Radix.WideTag k) : BoundedRounds k := by
  intro δ β hδ hδ' hβ hβ'
  have hδ₁ : δ ≤ 1 := by linarith
  obtain ⟨s, hs, hv, hp, ratio, unit, _, overhead, ⟨window⟩, restarts⟩ :=
    restart_plan tag sync hδ hδ₁
  obtain ⟨A, J, control⟩ := SphereScale.controlled window.F s window.coefficient window.p window.l window.b
  obtain ⟨H, hH, restart⟩ := restarts J
  obtain ⟨L, terminal⟩ := Current.finish
  let B := 5 * A + 2
  let G := max groupPower (3 * J + 4)
  have hD : 8 ≤ s.D := localDegree_large.trans window.large.le
  obtain ⟨p, E, C, q, admissible, hD', hf, hOver, allow, hE, expG, expL, hq, enough, initMeta⟩ :=
    s.assembly_design J G H L B hD hv hp ratio
  refine ⟨p, A, window.T₀, q, C, window.F, window.field, inferInstance, window.ext, hq, ?_⟩
  intro a b ξ ha small hb hb' hξ
  have hqa : (p.groupRate * q : ℕ) * a ≤ b := by
    refine le_trans ?_ (small.le.trans hb)
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (by omega)) ha.le
  have ha₁ : a ≤ 1 := by
    have hN : (1 : ℝ) ≤ (p.groupRate + p.groupRate * q + 1 : ℕ) :=
      by exact_mod_cast (show 1 ≤ p.groupRate + p.groupRate * q + 1 by omega)
    have he := mul_le_mul_of_nonneg_right hN ha.le
    linarith only [he, small, hβ']
  let σ := a * δ / 12
  have hσ : 0 < σ := by unfold σ; positivity
  have hσ₁ : σ ≤ 1 := by
    have h := mul_le_mul ha₁ hδ₁ hδ.le (by norm_num : 0 ≤ (1 : ℝ))
    unfold σ
    linarith only [h]
  let d := G + H + L + 2
  let τ := σ / (d : ℝ)
  have ht : 0 < τ := by unfold τ d; positivity
  have tolerance {t : ℕ} (ht' : t ≤ d) : (t : ℝ) * τ ≤ σ := calc
    _ ≤ (d : ℝ) * τ := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr ht') ht.le
    _ = σ := by
      have hd : (d : ℝ) ≠ 0 := by unfold d; positivity
      unfold τ
      field_simp
  obtain ⟨R, prices⟩ := Contraction.Prices.eventual tag ht
  let M := 1 + (7 + max R 1) * (G + H + L + 1)
  have reserve {t : ℕ} (ht : t ≤ G + H + L + 1) : (7 + max R 1) * t ≤ M :=
    (Nat.mul_le_mul_left _ ht).trans (Nat.le_add_left ..)
  let margin := (J + s.d + s.p + 1) + (groupCoefficient s J + s.d + s.p + 2 * E + 6) + (frameRate s J + 2 * E + 1)
  refine ⟨M, s.d + s.p + 1, margin, ?_⟩
  intro J₀ hJ
  let initC := 10000 + 280 * J₀ + 140
  let roundC := Current.roundCostFactor s B J G H J₀
  let gateC : ℝ := 2 ^ (max G H + 2 * p.groupRate * q)
  let endC := terminalFactor p s q L J₀
  let C₁ := 1 + initC + roundC + gateC + endC
  let r := 2 * (G + H + L + 1) + 2
  let keys := 5 + J + 2 ^ H + 3
  have hinitC : 0 ≤ initC := by unfold initC; positivity
  have hroundC : 0 ≤ roundC := by unfold roundC Current.roundCostFactor; positivity
  have hgateC : 0 ≤ gateC := by unfold gateC; positivity
  have hendC : 0 ≤ endC := zero_le_one.trans (terminalFactor_one p s q L hJ)
  have hC₁ : 1 ≤ C₁ := by unfold C₁; linarith
  have hin : initC ≤ C₁ := by unfold C₁; linarith
  have hround : roundC ≤ C₁ := by unfold C₁; linarith
  have hgate : gateC ≤ C₁ := by unfold C₁; linarith
  have hend : endC ≤ C₁ := by unfold C₁; linarith
  have roundR : 2 * max G H ≤ r := by unfold r; omega
  have endR : 2 * (L + 1) ≤ r := by unfold r; omega
  refine ⟨C₁, r, keys, 2, hC₁, ?_⟩
  filter_upwards [prices] with n priceExists
  dsimp only
  intro hh hl v ok fit large hspan
  have span : ((v.span + s.d + s.p + 1 : ℕ) : ℝ) ≤ J₀ * (Real.log (Nat.clog 2 n)) ^ 2 := by
    simpa only [Nat.add_assoc] using hspan
  intro F _ _ _ _ _ fieldLo fieldHi x y G₀ m u labels hm hm₂ hsize had few hu hepos _ he
  obtain ⟨price, space, wide, priceW⟩ := priceExists F
  have hw : 16 * Nat.clog 2 n ≤ price.w := space.ge
  obtain ⟨P, i, z, exactPower, current, empty⟩ :=
    starting_layer_of_box ok fit (hβ.trans_le hb) hm hD (hf ▸ p.floor_le) fieldHi allow
      G₀ had hsize few hu
  have height : (P.height : ℝ) + 1 ≤ J₀ * (Real.log (Nat.clog 2 n)) ^ 2 := by
    have hb₀ := Nat.add_le_add_right current.height 1
    exact (by exact_mod_cast hb₀ : (P.height : ℝ) + 1 ≤ ((v.span + s.d + s.p + 1 : ℕ) : ℝ)).trans span
  have startup := current.init_budget fit empty hm₂ (by unfold M; omega) initMeta
    (by omega : 1 ≤ E) (by unfold margin at large; omega) hJ (by linarith) hl height
  let h : ℝ := Nat.clog 2 n
  let exp := v.expense h m (wd x + wd y) q
  let width := (p.D : ℝ) * (v.finalWidth : ℝ)
  have h₀ : 0 ≤ h := by positivity
  have hExp : 0 ≤ exp := by unfold exp Levels.expense Levels.finalBudget; positivity
  have hWidth : 0 ≤ width := by unfold width; positivity
  have hpow : 1 ≤ h ^ σ := Real.one_le_rpow (by linarith) hσ.le
  have budget (j : ℕ) {D : ℝ} (hD : D ≤ C₁) (hj : j ≤ r) {X : ℝ} (hx : 0 ≤ X) :
      D * (Real.log h) ^ j * h ^ σ * X ≤ C₁ * (Real.log h) ^ r * h ^ σ * X :=
    factor_le hD (zero_le_one.trans hC₁) hl hj h₀ hx
  have startCost : ((140 * (P.snapshot.port.width + v.batch * (wd x + wd y)) + 1 : ℕ) : ℝ) ≤
      C₁ * (Real.log h) ^ r * h ^ σ * exp := calc
    _ ≤ initC * (Real.log h) ^ 2 * exp := startup
    _ ≤ initC * (Real.log h) ^ 2 * h ^ σ * exp :=
      mul_le_mul_of_nonneg_right (le_mul_of_one_le_right (by positivity) hpow) hExp
    _ ≤ _ := budget 2 hin (by unfold r; omega) hExp
  let good := fun j (Q : Encoded F (copies x v.batch) (copies y v.batch)) =>
    ∃ T : Layer F (copies x v.batch) (copies y v.batch), v.Current s n m j E T ∧ Q = T.encoded
  refine ⟨P.encoded, good, i, z, ⟨P, current, rfl⟩, exactPower, startCost, ?_, ?_⟩
  · rintro j hj _ ⟨Q, cur, rfl⟩
    obtain ⟨low, high⟩ := ok.width_window hj.le
    obtain ⟨pchar, repr⟩ := window.extension F high fieldLo
    let _ := pchar
    obtain ⟨d₀, z₀, sc, ready, hz, lo, up⟩ := window.scales (v.width j) low
    obtain ⟨Q', L₁, u₁, c₁, cur', few', cap', cost', run⟩ :=
      cur.paid_round ok fit control restart admissible sc ready repr fieldHi hs unit overhead hz lo up
        hD' hOver hj hm hm₂ hepos he
        (by unfold margin at large; omega) (by unfold margin at large; omega) (by unfold margin at large; omega)
        (Nat.le_max_left ..) (Nat.le_max_right ..) hH expG enough hqa hh hl ht.le
        (tolerance (by unfold d; omega)) (tolerance (by unfold d; omega)) hσ₁
        priceW hw wide (reserve (by omega)) (reserve (by omega)) hJ span
    refine ⟨Q'.encoded, L₁, u₁, c₁, ⟨Q', cur', rfl⟩, few'.trans (Nat.mul_le_mul_right _ (Nat.le_add_right ..)),
      ?_, cost'.trans (budget _ hround roundR hExp), run⟩
    apply cap'.trans
    simpa only [pow_zero, mul_one] using (budget 0 hgate (Nat.zero_le _) hWidth)
  · rintro _ ⟨Q, cur, rfl⟩
    obtain ⟨L₁, few', run⟩ := terminal (F:=F) (Q:=Q) price cur fit hm₂
      (by unfold margin at large; omega) hw
    have heq : wd (copies x v.batch) + wd (copies y v.batch) = v.batch * (wd x + wd y) := by
      rw [wd_copies, wd_copies, Nat.mul_add]
    rw [heq] at run
    obtain ⟨cap', cost'⟩ := paid_finish v s price m (wd x + wd y) ok fit expL hh hl ht.le
      (tolerance (by unfold d; omega)) priceW wide (reserve (by omega)) enough hqa hJ span
    refine ⟨L₁, _, _, few'.trans ?_, cap'.trans (budget _ hend endR hWidth),
      cost'.trans (budget _ hend endR hExp), run⟩
    have hN : 2 ≤ Nat.clog 2 n := by exact_mod_cast hh
    have hN₂ : 0 < (Nat.clog 2 n) ^ 2 := pow_pos (Nat.zero_lt_two.trans_le hN) _
    exact (show 3 ≤ keys from Nat.le_add_left ..).trans (Nat.le_mul_of_pos_right _ hN₂)

end Unification.OmegaNetworks.Compression.Rounds
end
