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

/-! ## Where a partial refund can go

The two real amplitudes are the refundable edge share (square root)
and a freely specified incoming bath mode. Each cycle uses a different
mode. The rotation is reversible even for correlated incoming data.
-/

def scatter (α : ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  (cos α * p.1 - sin α * p.2, sin α * p.1 + cos α * p.2)

theorem scatter_inverse (α : ℝ) (p : ℝ × ℝ) :
    scatter (-α) (scatter α p) = p := by
  ext <;> simp only [scatter, cos_neg, sin_neg]
  · linear_combination p.1 * Real.sin_sq_add_cos_sq α
  · linear_combination p.2 * Real.sin_sq_add_cos_sq α

theorem scatter_energy (α : ℝ) (p : ℝ × ℝ) :
    (scatter α p).1 ^ 2 + (scatter α p).2 ^ 2 = p.1 ^ 2 + p.2 ^ 2 := by
  simp only [scatter]
  linear_combination (p.1 ^ 2 + p.2 ^ 2) * Real.sin_sq_add_cos_sq α

def refundAmp (k : ℕ) :=
  √(switchWork σ (false, (cubeShift d)^[k] x) (slots d (0,i)).val)

theorem refund_sq (k : ℕ) :
    refundAmp σ x i k ^ 2 =
    switchWork σ (false, (cubeShift d)^[k] x) (slots d (0,i)).val := by
  apply sq_sqrt
  rw [origin_charge]
  exact div_nonneg (mul_nonneg (stiffness_pos σ 0 (-1) i).le (sq_nonneg _)) (by norm_num)

variable (α : ℝ) (b : ℕ → ℝ) (N : ℕ)

def outgoing (k : ℕ) := (scatter α (refundAmp σ x i k, b k)).2

/-- A silent incoming channel gives exactly the earlier loss bill. -/
theorem empty_input_bill :
    ∑ k ∈ Finset.range N, outgoing σ x i α (fun _ => 0) k ^ 2 =
      lossBill σ x i (cos α ^ 2) N := by
  unfold lossBill
  apply Finset.sum_congr rfl
  intro k _
  rw [origin_refund, outgoing, scatter]
  simp only [mul_zero, add_zero, mul_pow, refund_sq]
  linear_combination (switchWork σ (false, (cubeShift d)^[k] x)
    (slots d (0,i)).val) * Real.sin_sq_add_cos_sq α

/-- Completing the square keeps the interference term for arbitrary inputs. -/
theorem scattering_identity (a u : ℝ) :
    (1 + cos α ^ 2) * (u ^ 2 + (scatter α (a,u)).2 ^ 2) =
    sin α ^ 2 * a ^ 2 + ((1 + cos α ^ 2) * u + sin α * cos α * a) ^ 2 := by
  simp only [scatter]
  ring

theorem scattering_bound :
    lossBill σ x i (cos α ^ 2) N ≤ (1 + cos α ^ 2) *
      ∑ k ∈ Finset.range N, (b k ^ 2 + outgoing σ x i α b k ^ 2) := by
  rw [← empty_input_bill, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro k _
  unfold outgoing
  rw [scattering_identity]
  simp only [scatter, mul_zero, add_zero, mul_pow]
  exact le_add_of_nonneg_right (sq_nonneg _)

/-- Even a bath chosen with knowledge of the whole signal cannot sustain
alternating readings with finite total incoming and outgoing energy. -/
theorem alternating_no_finite_bath (ha : sin α ≠ 0)
    (hx : ∀ k : ℕ, let y := (cubeShift d)^[k] x
      ((y 0 i).val = 0 ∧ (y 1 i).val = 1) ∨ ((y 0 i).val = 1 ∧ (y 1 i).val = 0)) :
    ¬ Summable (fun k => b k ^ 2 + outgoing σ x i α b k ^ 2) := by
  intro hs
  let L := (1 - cos α ^ 2) *
    (stiffness σ (slots d (0,i)).val (slots d (-1,i)).val * π^2 / 16)
  have hp : 0 < L := by
    have hsin : 0 < 1 - cos α ^ 2 := by
      linarith [Real.sin_sq_add_cos_sq α, sq_pos_of_ne_zero ha]
    have hc := stiffness_pos σ 0 (-1) i
    unfold L
    positivity
  obtain ⟨m,hm⟩ := exists_nat_gt ((1 + cos α ^ 2) *
    (∑' k, (b k ^ 2 + outgoing σ x i α b k ^ 2)) / L)
  have hu := scattering_bound σ x i α b m
  rw [alternating_loss σ x i _ m hx] at hu
  exact (not_lt_of_ge (hu.trans (mul_le_mul_of_nonneg_left
    (hs.sum_le_tsum (Finset.range m) (fun k _ => by positivity)) (by positivity))))
      ((div_lt_iff₀ hp).mp hm)


/-- Exact criterion for the existence of a finite-energy scattering history.
The reverse implication already works with a silent input. -/
theorem finite_scattering_iff (ha : sin α ≠ 0) :
    (∃ u : ℕ → ℝ, Summable (fun k => u k ^ 2 + outgoing σ x i α u k ^ 2)) ↔
      Summable (fun k => refundAmp σ x i k ^ 2) := by
  constructor
  · rintro ⟨u,hu⟩
    have hp := sq_pos_of_ne_zero ha
    have hd := (hu.mul_left (1 + cos α ^ 2)).div_const (sin α ^ 2)
    refine Summable.of_nonneg_of_le (fun _ => sq_nonneg _) (fun k => ?_) hd
    apply (le_div_iff₀ hp).mpr
    rw [mul_comm, outgoing, scattering_identity]
    exact le_add_of_nonneg_right (sq_nonneg _)
  · intro hs
    refine ⟨fun _ => 0, ?_⟩
    simpa only [outgoing, scatter, mul_zero, add_zero, zero_pow (by decide : 2 ≠ 0),
      zero_add, mul_pow] using hs.mul_left (sin α ^ 2)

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
#print axioms Unification.PrimeTransport.Exchange.scatter_inverse
#print axioms Unification.PrimeTransport.Exchange.scatter_energy
#print axioms Unification.PrimeTransport.Exchange.refund_sq
#print axioms Unification.PrimeTransport.Exchange.empty_input_bill
#print axioms Unification.PrimeTransport.Exchange.scattering_identity
#print axioms Unification.PrimeTransport.Exchange.scattering_bound
#print axioms Unification.PrimeTransport.Exchange.alternating_no_finite_bath
#print axioms Unification.PrimeTransport.Exchange.finite_scattering_iff
