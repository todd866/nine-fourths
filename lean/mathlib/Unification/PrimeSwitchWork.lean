import Unification.PrimePulseSpine

/-!
# Reversible work at the matching switches

A Boolean selects the next matching. Each port carries half the energy of
its active edge. An ideal local store pays changes of that share and
recovers decreases without loss. This is a discrete work protocol for
the switched Hamiltonian. It does not power a clock or compensate the
separate log-frequency observable.
-/
noncomputable section
namespace Unification.PrimeTransport.Exchange

open PrimeOrbitStates ChannelBound Real

variable {d : ℕ} [NeZero d] (σ : ℝ)

abbrev SwitchState (d : ℕ) := Bool × CubeRecord d

def matching (b : Bool) := if b then secondPair else firstPair

def advance (z : SwitchState d) : SwitchState d :=
  (!z.1, reindex (matching z.1) z.2)

def retreat (z : SwitchState d) : SwitchState d :=
  (!z.1, reindex (matching (!z.1)) z.2)

omit [NeZero d] in
theorem switch_inverse :
    Function.LeftInverse (retreat (d := d)) advance ∧
    Function.RightInverse (retreat (d := d)) advance := by
  constructor <;> rintro ⟨b,x⟩ <;> cases b <;>
    simp [advance, retreat, matching, reindex_involutive firstPair_involutive x,
      reindex_involutive secondPair_involutive x]

omit [NeZero d] in
theorem switch_cycle (x : CubeRecord d) :
    advance (advance (false,x)) = (false, cubeShift d x) := by
  simp [advance, matching, reindex_layers]

def share (z : SwitchState d) (n : ℕ) :=
  edgeEnergy σ (matching z.1) z.2 0 n / 2

def capacity (n : ℕ) := weight σ n * π / 16

def reserve (z : SwitchState d) (n : ℕ) := capacity σ n - share σ z n

def switchWork (z : SwitchState d) (n : ℕ) :=
  share σ (advance z) n - share σ z n

variable (z : SwitchState d) (n : ℕ)

theorem share_bounds : 0 ≤ share σ z n ∧ share σ z n ≤ capacity σ n := by
  obtain ⟨hl,hu⟩ := edgeEnergy_bounds σ (matching z.1) z.2 0 n
  unfold share capacity
  constructor <;> linarith

theorem reserve_bounds : 0 ≤ reserve σ z n ∧ reserve σ z n ≤ capacity σ n := by
  obtain ⟨hl,hu⟩ := share_bounds σ z n
  unfold reserve
  constructor <;> linarith

theorem store_update :
    reserve σ z n - switchWork σ z n = reserve σ (advance z) n := by
  unfold reserve switchWork
  ring

theorem store_total (h : 1 < σ) :
    Summable (reserve σ z) ∧
    (∑' k, reserve σ z k) + (∑' k, share σ z k) = (∑' k, weight σ k) * π / 16 := by
  have hw := (((weight_summable_iff σ).mpr h).hasSum.mul_right π).div_const 16
  have hc : Summable (capacity σ) := hw.summable
  have hs := Summable.of_nonneg_of_le (fun k => (share_bounds σ z k).1)
    (fun k => (share_bounds σ z k).2) hc
  have hr : Summable (reserve σ z) := hc.sub hs
  refine ⟨hr, ?_⟩
  rw [← hr.tsum_add hs]
  exact (tsum_congr (fun k => sub_add_cancel (capacity σ k) (share σ z k))).trans hw.tsum_eq

theorem net_work (N : ℕ) :
    ∑ k ∈ Finset.range N, switchWork σ (advance^[k] z) n =
      share σ (advance^[N] z) n - share σ z n := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ, ih, Function.iterate_succ_apply']
    unfold switchWork
    ring

theorem work_bound (N : ℕ) :
    |∑ k ∈ Finset.range N, switchWork σ (advance^[k] z) n| ≤ capacity σ n := by
  rw [net_work, abs_le]
  obtain ⟨a,b⟩ := share_bounds σ z n
  obtain ⟨c,e⟩ := share_bounds σ (advance^[N] z) n
  constructor <;> linarith

theorem uniform_net_bound (h : 1 < σ) (N : ℕ) :
    (∑' m, |∑ k ∈ Finset.range N, switchWork σ (advance^[k] z) m|) ≤
      (∑' m, weight σ m) * π / 16 := by
  have hw := (((weight_summable_iff σ).mpr h).hasSum.mul_right π).div_const 16
  have hc : Summable (capacity σ) := hw.summable
  have he := Summable.of_nonneg_of_le (fun _ => abs_nonneg _)
    (fun k => work_bound σ z k N) hc
  exact (he.tsum_le_tsum (fun k => work_bound σ z k N) hc).trans_eq hw.tsum_eq

variable (x : CubeRecord d) (i : Fin d)

theorem origin_first :
    share σ (false,x) (slots d (0,i)).val = 0 := by
  unfold share
  rw [edgeEnergy_fixed, zero_div]
  rw [partner_slot]
  simp [matching, firstPair]

theorem origin_charge :
    switchWork σ (false,x) (slots d (0,i)).val =
      stiffness σ (slots d (0,i)).val (slots d (-1,i)).val *
        (arccos (x 0 i).val - arccos (x 1 i).val)^2 / 4 := by
  rw [switchWork, origin_first, sub_zero, share, edgeEnergy_eq, partner_slot,
    lift_slot, lift_slot]
  simp [advance, matching, reindex, firstPair, secondPair]
  ring

theorem origin_refund :
    switchWork σ (advance (false,x)) (slots d (0,i)).val =
      -switchWork σ (false,x) (slots d (0,i)).val := by
  rw [switchWork, switch_cycle, origin_first, switchWork, origin_first]
  ring

theorem charge_zero_iff :
    switchWork σ (false,x) (slots d (0,i)).val = 0 ↔
      (x 0 i).val = (x 1 i).val := by
  rw [origin_charge, div_eq_zero_iff, or_iff_left (by norm_num : (4:ℝ) ≠ 0),
    mul_eq_zero, or_iff_right (stiffness_pos σ 0 (-1) i).ne', sq_eq_zero_iff, sub_eq_zero]
  exact arccos_inj (by linarith [(x 0 i).property.1]) (x 0 i).property.2
    (by linarith [(x 1 i).property.1]) (x 1 i).property.2

/-- Extremal adjacent readings repeat the same positive charge in either order. -/
theorem alternating_charge
    (hx : ((x 0 i).val = 0 ∧ (x 1 i).val = 1) ∨
          ((x 0 i).val = 1 ∧ (x 1 i).val = 0)) :
    switchWork σ (false,x) (slots d (0,i)).val =
      stiffness σ (slots d (0,i)).val (slots d (-1,i)).val * π^2 / 16 := by
  rw [origin_charge]
  rcases hx with ⟨a,b⟩ | ⟨a,b⟩ <;> rw [a,b,arccos_zero,arccos_one] <;> ring

def lossBill (ρ : ℝ) (N : ℕ) :=
  ∑ k ∈ Finset.range N, (switchWork σ (false, (cubeShift d)^[k] x) (slots d (0,i)).val +
    ρ * switchWork σ (advance (false, (cubeShift d)^[k] x)) (slots d (0,i)).val)

/-- For alternating endpoints the unpaid fraction of every refund accumulates. -/
theorem alternating_loss (ρ : ℝ) (N : ℕ)
    (hx : ∀ k : ℕ, let y := (cubeShift d)^[k] x
      ((y 0 i).val = 0 ∧ (y 1 i).val = 1) ∨ ((y 0 i).val = 1 ∧ (y 1 i).val = 0)) :
    lossBill σ x i ρ N = N * ((1-ρ) *
      (stiffness σ (slots d (0,i)).val (slots d (-1,i)).val * π^2 / 16)) := by
  unfold lossBill
  conv_rhs => rw [← nsmul_eq_mul, ← Finset.card_range N, ← Finset.sum_const]
  apply Finset.sum_congr rfl
  intro k _
  rw [origin_refund, alternating_charge σ _ i (hx k)]
  ring

end Unification.PrimeTransport.Exchange

#print axioms Unification.PrimeTransport.Exchange.switch_inverse
#print axioms Unification.PrimeTransport.Exchange.switch_cycle
#print axioms Unification.PrimeTransport.Exchange.share_bounds
#print axioms Unification.PrimeTransport.Exchange.reserve_bounds
#print axioms Unification.PrimeTransport.Exchange.store_update
#print axioms Unification.PrimeTransport.Exchange.store_total
#print axioms Unification.PrimeTransport.Exchange.net_work
#print axioms Unification.PrimeTransport.Exchange.work_bound
#print axioms Unification.PrimeTransport.Exchange.uniform_net_bound
#print axioms Unification.PrimeTransport.Exchange.origin_first
#print axioms Unification.PrimeTransport.Exchange.origin_charge
#print axioms Unification.PrimeTransport.Exchange.origin_refund
#print axioms Unification.PrimeTransport.Exchange.charge_zero_iff
#print axioms Unification.PrimeTransport.Exchange.alternating_charge
#print axioms Unification.PrimeTransport.Exchange.alternating_loss
