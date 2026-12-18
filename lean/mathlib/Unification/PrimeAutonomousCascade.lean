import Unification.PrimeTriadFlow
import Unification.HilbertHydrodynamics.ChainTail

/-!
# An autonomous nearest-neighbour trajectory

Write uₙ in coordinates of squared norm ∑ uₙ²/n!. In orthonormal
coordinates the adjacent coefficients are square roots. The trajectory
below solves one fixed system throughout, without changing the active
pair at prescribed times. It exists for positive and negative times.
The base action `residual` is defined as the remainder, so total action
in `priced_ledger` holds by definition, and its energy ledger is the
conservation of ∑ uₙ²/n! (`packet_total`) seen through that definition.
The result concerns an explicit orbit, not uniqueness on the whole
Hilbert space or a derivation of these coefficients from prime gaps.
-/
noncomputable section
namespace Unification.PrimeTransport.Exchange

open Real Filter Topology

def wave (R t : ℝ) (n : ℕ) := R * exp (-(t^2)/2) * t^n

def packet (R t : ℝ) (n : ℕ) := wave R t n ^ 2 / n.factorial

variable (R t : ℝ)

theorem wave_equation (n : ℕ) :
    HasDerivAt (fun s => wave R s n)
      ((n:ℝ) * wave R t (n-1) - wave R t (n+1)) t := by
  have hd := ((((hasDerivAt_id' t).pow 2).neg.div_const 2).exp.const_mul R).mul
    ((hasDerivAt_id' t).pow n)
  refine hd.congr_deriv ?_
  unfold wave
  simp only [Pi.neg_apply, Pi.pow_apply]
  rw [pow_succ t n]
  ring

theorem wave_reverse (n : ℕ) :
    wave R (-t) n = (-1:ℝ)^n * wave R t n := by
  unfold wave
  rw [neg_sq, show (-t)^n = (-1:ℝ)^n*t^n by rw [← mul_pow, neg_one_mul]]
  ring

theorem packet_formula (n : ℕ) :
    packet R t n = R^2 * exp (-(t^2)) * ((t^2)^n / n.factorial) := by
  unfold packet wave
  rw [mul_pow, mul_pow, sq (exp _), ← exp_add,
    show -(t^2)/2 + -(t^2)/2 = -(t^2) by ring, ← pow_mul, mul_comm n 2, pow_mul]
  ring

theorem wave_overlap (s : ℝ) :
    HasSum (fun n : ℕ => wave R t n * wave R s n / n.factorial)
      (R^2 * exp (-((t-s)^2)/2)) := by
  have h := (NormedSpace.expSeries_div_hasSum_exp (t*s)).mul_left
    (R^2 * exp (-(t^2)/2) * exp (-(s^2)/2))
  rw [← Real.exp_eq_exp_ℝ, mul_assoc, mul_assoc, ← exp_add, ← exp_add] at h
  convert h using 1
  · funext n
    unfold wave
    rw [mul_pow, exp_add]
    ring
  · congr 2
    ring

theorem packet_total : HasSum (packet R t) (R^2) := by
  change HasSum (fun n => wave R t n ^ 2 / n.factorial) _
  simpa only [sub_self, zero_pow (by decide : 2 ≠ 0), neg_zero, zero_div,
    exp_zero, mul_one, ← sq, packet] using wave_overlap R t t

theorem packet_nonneg (n : ℕ) : 0 ≤ packet R t n :=
  div_nonneg (sq_nonneg _) (by positivity)

theorem packet_escape (n : ℕ) :
    Tendsto (fun s => packet R s n) atTop (𝓝 0) := by
  have ht : Tendsto (fun s : ℝ => s^2) atTop atTop :=
    tendsto_pow_atTop (by decide : 2 ≠ 0)
  have h := (((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero n).comp ht).const_mul
    (R^2)).div_const (n.factorial : ℝ)
  simp only [mul_zero, zero_div] at h
  apply h.congr
  intro s
  rw [packet_formula, Function.comp_apply]
  ring


variable (ω : ℝ) (p : ℕ → ℝ)

def pricedAction (n : ℕ) := (p n - ω)⁻¹ * packet R t n

def residual := 1 - ∑' n, pricedAction R t ω p n

theorem priced_budget (hr : 0 < R^2) (hg : ∀ n, ω + R^2 ≤ p n) :
    Summable (pricedAction R t ω p) ∧ 0 ≤ residual R t ω p ∧ residual R t ω p ≤ 1 := by
  have gap (n : ℕ) : R^2 ≤ p n - ω := by linarith [hg n]
  have lo (n : ℕ) : 0 ≤ pricedAction R t ω p n :=
    mul_nonneg (inv_nonneg.mpr (hr.le.trans (gap n))) (packet_nonneg R t n)
  have hi (n : ℕ) : pricedAction R t ω p n ≤ (R^2)⁻¹ * packet R t n :=
    mul_le_mul_of_nonneg_right (by simpa only [one_div] using one_div_le_one_div_of_le hr (gap n)) (packet_nonneg R t n)
  have hb := (packet_total R t).mul_left (R^2)⁻¹
  have hs := Summable.of_nonneg_of_le lo hi hb.summable
  have hu := (hs.tsum_le_tsum hi hb.summable).trans_eq hb.tsum_eq
  rw [inv_mul_cancel₀ hr.ne'] at hu
  exact ⟨hs, sub_nonneg.mpr hu, sub_le_self _ (tsum_nonneg lo)⟩

theorem priced_ledger (hr : 0 < R^2) (hg : ∀ n, ω + R^2 ≤ p n) :
    residual R t ω p + (∑' n, pricedAction R t ω p n) = 1 ∧
    HasSum (fun n => p n * pricedAction R t ω p n)
      (ω + R^2 - ω * residual R t ω p) := by
  refine ⟨sub_add_cancel _ _, ?_⟩
  have hs := (priced_budget R t ω p hr hg).1
  have hb := (packet_total R t).add (hs.hasSum.mul_left ω)
  convert hb using 1
  · funext n
    have hn : 0 < p n - ω := by linarith [hg n]
    unfold pricedAction
    field_simp
    ring
  · unfold residual
    ring

theorem priced_limit (hp : Tendsto p atTop atTop) (hr : 0 < R^2)
    (hg : ∀ n, ω + R^2 ≤ p n) :
    Tendsto (fun s => residual R s ω p) atTop (𝓝 1) ∧
    Tendsto (fun s => ∑' n, p n * pricedAction R s ω p n) atTop (𝓝 (R^2)) := by
  have ht : Tendsto (fun n => p n - ω) atTop atTop := by
    apply tendsto_atTop.2
    intro b
    filter_upwards [hp.eventually (eventually_ge_atTop (b+ω))] with n hn
    exact le_sub_iff_add_le.mpr hn
  have hz : Tendsto (fun s => ∑' n, pricedAction R s ω p n) atTop (𝓝 0) := by
    apply tendsto_iff_seq_tendsto.mpr
    intro s hs
    exact HilbertSpine.Chain.weighted_escape (f := fun k => packet R (s k))
      (w := fun n => (p n - ω)⁻¹) (M := R^2)
      (fun k => packet_nonneg R (s k)) (fun k => (packet_total R (s k)).summable)
      (fun k => (packet_total R (s k)).tsum_eq.le) (fun n => (packet_escape R n).comp hs)
      (fun n => inv_nonneg.mpr (by linarith [hg n])) ht.inv_tendsto_atTop
  have hbase : Tendsto (fun s => residual R s ω p) atTop (𝓝 1) := by
    simpa only [sub_zero, residual] using (tendsto_const_nhds (x := (1:ℝ))).sub hz
  refine ⟨hbase, ?_⟩
  have h := (tendsto_const_nhds (x := ω + R^2)).sub (hbase.const_mul ω)
  rw [mul_one, add_sub_cancel_left] at h
  exact h.congr fun s => (priced_ledger R s ω p hr hg).2.tsum_eq.symm


variable (primes : ℕ → Nat.Primes)

abbrev movingAction := pricedAction R t ω (logPrice primes)
abbrev remaining := residual R t ω (logPrice primes)

theorem moving_budget (hr : 0 < R^2) (hg : ∀ n, ω + R^2 ≤ logPrice primes n) :
    Summable (movingAction R t ω primes) ∧ 0 ≤ remaining R t ω primes ∧
    remaining R t ω primes ≤ 1 :=
  priced_budget R t ω _ hr hg

theorem autonomous_ledger (hr : 0 < R^2) (hg : ∀ n, ω + R^2 ≤ logPrice primes n) :
    remaining R t ω primes + (∑' n, movingAction R t ω primes n) = 1 ∧
    HasSum (fun n => logPrice primes n * movingAction R t ω primes n)
      (ω + R^2 - ω * remaining R t ω primes) :=
  priced_ledger R t ω _ hr hg

theorem autonomous_limit (hp : Function.Injective primes) (hr : 0 < R^2)
    (hg : ∀ n, ω + R^2 ≤ logPrice primes n) :
    Tendsto (fun s => remaining R s ω primes) atTop (𝓝 1) ∧
    Tendsto (fun s => ∑' n, logPrice primes n * movingAction R s ω primes n) atTop (𝓝 (R^2)) :=
  priced_limit R ω _ (price_escape primes hp) hr hg

def current (n : ℕ) := 2 * wave R t n * wave R t (n+1) / n.factorial

theorem current_eq (n : ℕ) : current R t n = 2*t*packet R t n := by
  unfold current packet wave
  rw [pow_succ t n]
  ring

theorem current_reverse (n : ℕ) : current R (-t) n = -current R t n := by
  rw [current_eq, current_eq, packet_formula, packet_formula, neg_sq]
  ring

theorem cell_flux (n : ℕ) :
    HasDerivAt (fun s => packet R s (n+1))
      (current R t n - current R t (n+1)) t := by
  refine (((wave_equation R t (n+1)).pow 2).div_const ((n+1).factorial:ℝ)).congr_deriv ?_
  simp only [current, Nat.add_sub_cancel, Nat.factorial_succ, Nat.cast_mul,
    Nat.cast_add, Nat.cast_one, Nat.reduceSub, pow_one]
  have h0 : (0:ℝ) < n.factorial := by positivity
  field_simp
  ring

/-- The change in any initial block is exactly the flux at its outer edge. -/
theorem finite_flux (n : ℕ) :
    HasDerivAt (fun s => ∑ k ∈ Finset.range (n+1), packet R s k) (-current R t n) t := by
  induction n with
  | zero =>
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
    refine (((wave_equation R t 0).pow 2).div_const ((0:ℕ).factorial:ℝ)).congr_deriv ?_
    simp [current]
  | succ n ih =>
    simp only [Finset.sum_range_succ (n := n+1)]
    exact (ih.add (cell_flux R t n)).congr_deriv (by ring)

/-! ## Prime factor counts on the ladder

Use the arithmetic labels q pⁿ with q coprime to p. Count the
available copies of p in the upper label. Assuming the squared link
strength is that count gives the orthonormal neighbour equations.
This normalization is an explicit model assumption.
-/

def factorCount (p : Nat.Primes) (m : ℕ) : ℝ := m.factorization p.val

theorem count_product (r : Nat.Primes) {m l : ℕ} (hm : m ≠ 0) (hl : l ≠ 0) :
    factorCount r (m*l) = factorCount r m + factorCount r l := by
  simp [factorCount, Nat.factorization_mul hm hl]

theorem ladder_rigidity (r : Nat.Primes) {q : ℕ} (hq : q ≠ 0)
    (w : ℕ → ℝ) (hw : ∀ a b, a ≠ 0 → b ≠ 0 → w (a*b) = w a + w b)
    (hz : w q = 0) (hu : w r.val = 1) (n : ℕ) :
    w (q*r.val^n) = n := by
  induction n with
  | zero => simpa using hz
  | succ n ih =>
    rw [pow_succ, ← mul_assoc, hw _ _ (mul_ne_zero hq (pow_ne_zero _ r.property.ne_zero))
      r.property.ne_zero, ih, hu, Nat.cast_succ]

def link (r : Nat.Primes) (q n : ℕ) := √(factorCount r (q*r.val^(n+1)))

theorem link_eq (r : Nat.Primes) {q : ℕ} (hq : q ≠ 0) (hz : factorCount r q = 0) (n : ℕ) :
    link r q n = √((n:ℝ)+1) := by
  have hu : factorCount r r.val = 1 := by simp [factorCount, r.property.factorization_self]
  rw [link, ladder_rigidity r hq (factorCount r)
    (fun _ _ ha hb => count_product r ha hb) hz hu, Nat.cast_succ]

def normalized (n : ℕ) := wave R t n / √(n.factorial : ℝ)

theorem normalized_sq (n : ℕ) : normalized R t n ^ 2 = packet R t n := by
  rw [normalized, div_pow, sq_sqrt (by positivity)]
  rfl

theorem scaled_edge (n : ℕ) :
    √(((n+1).factorial : ℕ) : ℝ) = √((n:ℝ)+1) * √(n.factorial : ℝ) := by
  rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one, Real.sqrt_mul (by positivity)]

theorem ladder_origin (r : Nat.Primes) {q : ℕ} (hq : q ≠ 0) (hz : factorCount r q = 0) :
    HasDerivAt (fun s => normalized R s 0) (-(link r q 0) * normalized R t 1) t := by
  refine ((wave_equation R t 0).div_const (√((0:ℕ).factorial:ℝ))).congr_deriv ?_
  simp [normalized, link_eq r hq hz]

theorem ladder_equation (r : Nat.Primes) {q : ℕ} (hq : q ≠ 0) (hz : factorCount r q = 0)
    (n : ℕ) :
    HasDerivAt (fun s => normalized R s (n+1))
      (link r q n * normalized R t n - link r q (n+1) * normalized R t (n+2)) t := by
  refine ((wave_equation R t (n+1)).div_const (√(((n+1).factorial:ℕ):ℝ))).congr_deriv ?_
  rw [link_eq r hq hz, link_eq r hq hz]
  unfold normalized
  rw [scaled_edge (n+1), scaled_edge n, Nat.add_sub_cancel, Nat.cast_succ]
  have hx : 0 < (n.factorial : ℝ) := by positivity
  have hy : 0 < (n:ℝ)+1 := by positivity
  have hz' : 0 < ((n+1:ℕ) : ℝ)+1 := by positivity
  field_simp
  nlinarith only [congrArg (fun v : ℝ => v * wave R t n) (sq_sqrt hy.le)]

theorem ladder_price (r : Nat.Primes) {q : ℕ} (hq : q ≠ 0) (n : ℕ) :
    log ((q*r.val^n : ℕ) : ℝ) = log (q:ℝ) + n * log (r.val:ℝ) := by
  have hr := r.property.ne_zero
  rw [Nat.cast_mul, Nat.cast_pow, log_mul (by positivity) (by positivity), log_pow]


def arithmeticPrice (r : Nat.Primes) (q n : ℕ) := log ((q*r.val^n : ℕ) : ℝ)

theorem arithmetic_cascade (r : Nat.Primes) {q : ℕ} (hq : q ≠ 0)
    (hr : 0 < R^2) (hg : ω + R^2 ≤ log (q:ℝ)) :
    let ν := arithmeticPrice r q
    (∀ s : ℝ, 0 ≤ residual R s ω ν ∧ residual R s ω ν ≤ 1 ∧
      residual R s ω ν + (∑' n, pricedAction R s ω ν n) = 1 ∧
      HasSum (fun n => ν n * pricedAction R s ω ν n) (ω + R^2 - ω * residual R s ω ν)) ∧
    Tendsto (fun s => residual R s ω ν) atTop (𝓝 1) ∧
    Tendsto (fun s => ∑' n, ν n * pricedAction R s ω ν n) atTop (𝓝 (R^2)) := by
  intro ν
  have hp : 0 < log (r.val:ℝ) := log_pos (by exact_mod_cast r.property.one_lt)
  have hdom (n : ℕ) : ω + R^2 ≤ ν n := by
    change ω + R^2 ≤ log ((q*r.val^n : ℕ) : ℝ)
    rw [ladder_price r hq]
    exact hg.trans (le_add_of_nonneg_right (by positivity))
  have ht : Tendsto ν atTop atTop := by
    apply tendsto_atTop.2
    intro b
    obtain ⟨m,hm⟩ := exists_nat_gt ((b-log (q:ℝ)) / log (r.val:ℝ))
    filter_upwards [eventually_ge_atTop m] with n hn
    change b ≤ log ((q*r.val^n : ℕ) : ℝ)
    rw [ladder_price r hq]
    have hlt := (div_lt_iff₀ hp).mp (hm.trans_le (by exact_mod_cast hn : (m:ℝ) ≤ n))
    linarith
  refine ⟨fun s => ?_, priced_limit R ω ν ht hr hdom⟩
  obtain ⟨_,hl,hu⟩ := priced_budget R s ω ν hr hdom
  exact ⟨hl,hu,priced_ledger R s ω ν hr hdom⟩

end Unification.PrimeTransport.Exchange

#print axioms Unification.PrimeTransport.Exchange.wave_equation
#print axioms Unification.PrimeTransport.Exchange.wave_reverse
#print axioms Unification.PrimeTransport.Exchange.packet_formula
#print axioms Unification.PrimeTransport.Exchange.wave_overlap
#print axioms Unification.PrimeTransport.Exchange.packet_total
#print axioms Unification.PrimeTransport.Exchange.packet_nonneg
#print axioms Unification.PrimeTransport.Exchange.packet_escape
#print axioms Unification.PrimeTransport.Exchange.priced_budget
#print axioms Unification.PrimeTransport.Exchange.priced_ledger
#print axioms Unification.PrimeTransport.Exchange.priced_limit
#print axioms Unification.PrimeTransport.Exchange.moving_budget
#print axioms Unification.PrimeTransport.Exchange.autonomous_ledger
#print axioms Unification.PrimeTransport.Exchange.autonomous_limit
#print axioms Unification.PrimeTransport.Exchange.current_eq
#print axioms Unification.PrimeTransport.Exchange.current_reverse
#print axioms Unification.PrimeTransport.Exchange.cell_flux
#print axioms Unification.PrimeTransport.Exchange.finite_flux
#print axioms Unification.PrimeTransport.Exchange.count_product
#print axioms Unification.PrimeTransport.Exchange.ladder_rigidity
#print axioms Unification.PrimeTransport.Exchange.link_eq
#print axioms Unification.PrimeTransport.Exchange.normalized_sq
#print axioms Unification.PrimeTransport.Exchange.scaled_edge
#print axioms Unification.PrimeTransport.Exchange.ladder_origin
#print axioms Unification.PrimeTransport.Exchange.ladder_equation
#print axioms Unification.PrimeTransport.Exchange.ladder_price
#print axioms Unification.PrimeTransport.Exchange.arithmetic_cascade
