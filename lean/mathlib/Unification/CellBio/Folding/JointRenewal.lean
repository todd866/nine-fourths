import Unification.CellBio.Folding.DisorderedExchange
import Unification.CellBio.Folding.CoordinatedCoverage

/-! At equal mean turnover, replacing stalled units faster than working ones
raises output. When all proper marginals are uniform, only a reader of every
input can have such unequal rates.

The algebra allows signed inputs unless restricted explicitly.
Applications use nonnegative rates, durations and costs, errors and
fractions in [0,1], and nonnegative integer counts for realised events.
A stochastic interpretation requires normalised nonnegative rows. -/
namespace JointRenewal
open Unification.StatAudit CoordinatedCoverage DisorderedExchange
noncomputable section
variable {n : ℕ}

/-- Mean instantaneous replacement rate under one cue law. -/
def response (μ : BitDist n) (f : (Fin n → Bool) → ℝ) :=
  ∑ a, μ.pmf a * f a

/-- A reader invariant to one input cannot tell any two laws with
uniform proper marginals apart, even with graded action rates. -/
theorem omitted (μ ν : BitDist n)
    (hμ : properMarginals μ = properMarginals (uniformDist n))
    (hν : properMarginals ν = properMarginals (uniformDist n))
    (f : (Fin n → Bool) → ℝ) (k : Fin n) (miss : ∀ a, f (flipAt a k) = f a) :
    response μ f = response ν f := by
  let σ : Equiv.Perm (Fin n → Bool) :=
    ⟨fun a => flipAt a k, fun a => flipAt a k,
      fun a => flipAt_flipAt a k, fun a => flipAt_flipAt a k⟩
  have twice (p : BitDist n)
      (hp : properMarginals p = properMarginals (uniformDist n)) :
      response p f + response p f = ∑ a, (2/(2:ℝ)^n)*f a := by
    unfold response
    conv => lhs; rhs; rw [← Equiv.sum_comp σ (fun a => p.pmf a * f a)]
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro a _
    change p.pmf a * f a + p.pmf (flipAt a k) * f (flipAt a k) = _
    rw [miss, ← add_mul, edge_mass p hp]
  linarith only [twice μ hμ, twice ν hν]

/-- A noisy parity reader firing at rate a on a positive report, with
symmetric report error e, favours stalls precisely below half error. -/
theorem signal_order {a e : ℝ} (ha : 0 < a) :
    a*e < a*(1-e) ↔ e < 1/2 := by
  rw [mul_lt_mul_iff_right₀ ha]
  constructor <;> intro h <;> linarith

/-- A calibrated reader may reverse the two labels. Only chance
error destroys both orientations, assuming equal conditional errors. -/
theorem orientable {a e : ℝ} (ha : 0 < a) :
    (a*e < a*(1-e) ∨ a*(1-e) < a*e) ↔ e ≠ 1/2 := by
  rw [signal_order ha, mul_lt_mul_iff_right₀ ha, ne_iff_lt_or_gt]
  constructor <;> rintro (h|h)
  · exact Or.inl h
  · exact Or.inr (by linarith)
  · exact Or.inl h
  · exact Or.inr (by linarith)

/-- An odd error mask has at least one error. This upper bound on
the report error needs no independence between the input errors. -/
theorem report_error_bound (p : BitDist n) :
    (∑ b, p.pmf b * (if Odd (Finset.univ.filter (fun i => b i = true)).card
      then (1:ℝ) else 0)) ≤ ∑ i, ∑ b, p.pmf b * (if b i then (1:ℝ) else 0) := by
  rw [Finset.sum_comm]
  apply Finset.sum_le_sum
  intro b _
  rw [← Finset.mul_sum]
  apply mul_le_mul_of_nonneg_left _ (p.nonneg b)
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
  split
  · rename_i h
    obtain ⟨k,hk⟩ := h
    rw [hk]
    exact_mod_cast (show 1 ≤ 2*k+1 by omega)
  · positivity

/-- The mean budget lies between the two state-specific rates. -/
theorem straddle {U j x z k : ℝ} (hu : 0 < U) (hj : 0 < j)
    (order : x < z) (budget : x*U+z*j = k*(U+j)) : x < k ∧ k < z := by
  have h := add_pos hu hj
  constructor
  · apply (mul_lt_mul_iff_left₀ h).mp
    nlinarith only [budget, mul_lt_mul_of_pos_right order hj]
  · apply (mul_lt_mul_iff_left₀ h).mp
    nlinarith only [budget, mul_lt_mul_of_pos_right order hu]

/-- Reuse the two-site protection law for working sites and the
complementary even law for stalls. Report noise affects the action. -/
theorem cue_pair (hn : 1 ≤ n) (even : Even n) (a e : ℝ) :
    ∃ μ ν : BitDist n,
      properMarginals μ = properMarginals (uniformDist n) ∧
      properMarginals ν = properMarginals (uniformDist n) ∧
      μ.pmf (fun _ => false) = 0 ∧ μ.pmf (fun _ => true) = 0 ∧
      ∃ f, response μ f = a*e ∧ response ν f = a*(1-e) := by
  obtain ⟨μ,hμ,h0,h1⟩ := protect_both hn even
  let f := fun b : Fin n → Bool => if bitParity b = 0 then a*(1-e) else a*e
  refine ⟨μ,evenParityDist n hn,hμ,(evenParity_same_properMarginals hn).symm,h0,h1,f,?_,?_⟩
  · unfold response
    conv => rhs; rw [← one_mul (a*e), ← μ.sum_one, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro b _
    unfold f
    rw [forced_law μ hμ b, h0]
    split <;> simp
  · unfold response
    conv => rhs; rw [← one_mul (a*(1-e))]; lhs; rw [← (evenParityDist n hn).sum_one]
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro b _
    simp only [evenParityDist, f]
    split <;> simp

/-- Use the same mean turnover as any reader missing one bit.
X and Y are occupied-time output rates under the residence balances. Here x
and z are two given rates. That a joint reader can meet the budget is not stated. -/
theorem joint_gain (μ ν : BitDist n)
    (hμ : properMarginals μ = properMarginals (uniformDist n))
    (hν : properMarginals ν = properMarginals (uniformDist n))
    (f : (Fin n → Bool) → ℝ) (k : Fin n) (miss : ∀ b, f (flipAt b k) = f b)
    {B s r j q t m X Y x z : ℝ} (hb : 0 < B) (hs : 0 < s)
    (hr : 0 < r) (hj : 0 < j) (hq : 0 ≤ q) (ht : 0 ≤ t) (hm : 0 < m)
    (hx : 0 ≤ x) (order : x < z)
    (budget : x*(s+r*z)+z*j = response ν f*(s+r*z+j))
    (low : (B+q*response μ f)*((s+r*response ν f)*(1+t*response μ f)+
      j*(1+t*response ν f))*X = m^2*(s+r*response ν f))
    (high : (B+q*x)*((s+r*z)*(1+t*x)+j*(1+t*z))*Y = m^2*(s+r*z)) :
    X < Y := by
  rw [omitted μ ν hμ hν f k miss, ← add_mul] at low
  rw [matched_clock (t := t) budget] at high
  have hz := hx.trans order.le
  obtain ⟨h1,h2⟩ := straddle (by positivity) hj order budget
  have hk := hx.trans h1.le
  exact targeting_gain hb (by positivity) (by positivity)
    (add_lt_add_right (mul_lt_mul_of_pos_left h2 hr) s) hq hx h1.le hj hm low high

/-- A fair handover coin and a binary completion yield the change
in success probability as the mean product of their signed bits. -/
theorem probe_credit (swap stay : ℝ) :
    ((swap - (1-swap)) - (stay - (1-stay)))/2 = swap-stay := by ring

/-- Before the next completion, a stalled site must first recover.
At a ready site the next transition can prime it, stall it or end it. -/
theorem completion_order {R P J m j d u : ℝ}
    (hr : 0 < R) (hm : 0 < m) (hj : 0 ≤ j) (hd : 0 < d) (hu : 0 ≤ u)
    (ready : (m+j+d)*R = m*P+j*J)
    (stall : (u+d)*J = u*R) : J < R ∧ R < P := by
  have h : J < R := by
    apply (mul_lt_mul_iff_right₀ (show 0 < u+d by positivity)).mp
    rw [stall]
    nlinarith only [mul_pos hd hr]
  refine ⟨h,(mul_lt_mul_iff_right₀ hm).mp ?_⟩
  nlinarith only [ready, mul_pos hd hr, mul_le_mul_of_nonneg_left h.le hj]

/-- Conditional mean signed cue products are c at stalls and -c
during work. A ready replacement changes no completion probability. -/
theorem credit_direction {R P J r q stalled primed c : ℝ}
    (hJ : J < R) (hP : R < P) (hr : 0 < r) (hq : 0 ≤ q)
    (hs : 0 < stalled) (hp : 0 ≤ primed) :
    0 < stalled*c*((r*R+(1-r)*J)-J) +
      primed*(-c)*((q*R+(1-q)*P)-P) ↔ 0 < c := by
  have pos : 0 < stalled*r*(R-J)+primed*q*(P-R) := by
    have := sub_pos.mpr hJ
    have h := sub_pos.mpr hP
    positivity
  rw [← mul_pos_iff_of_pos_right pos (a := c)]
  apply Iff.of_eq
  congr 1
  ring

/-- With uniform score error at most b, a signal beyond twice the
error excludes every population-zero competitor and fixes its sign. -/
theorem credit_separation {score signal other b : ℝ}
    (margin : 2*b < signal) (fit : |score-signal| ≤ b) (null : |other| ≤ b) :
    |other| < score ∧ 0 < score := by
  rw [abs_le] at fit
  constructor <;> linarith [abs_nonneg other]

/-- Across a reversal of equal strength, retained evidence reduces
the new margin. A fresh majority is necessary for the correct
population sign. -/
theorem reversal_weight {old signal : ℝ} (hs : 0 < signal) :
    0 < (1-old)*signal + old*(-signal) ↔ old < 1/2 := by
  rw [show (1-old)*signal + old*(-signal) = (1-2*old)*signal by ring,
    mul_pos_iff_of_pos_right hs]
  constructor <;> intro h <;> linarith

/-- Exponential weighting discounts the old contribution geometrically. -/
theorem old_weight (w : ℕ → ℝ) {decay : ℝ} (start : w 0 = 1)
    (step : ∀ n, w (n+1) = decay*w n) (n : ℕ) :
    w n = decay^n := by
  induction n with
  | zero => simpa using start
  | succ n ih => rw [step, ih, pow_succ']

/-- Consequences of the three balances. One interpretation uses common
competing rates for vacancy and encounter before the first probe. -/
theorem first_probe {d a m j u R P J : ℝ}
    (exit : (d+a)*(R+P+J) = 1)
    (stall : (u+d+a)*J = j*(R+P))
    (prime : (m+j+d+a)*P = m*R) :
    (d+a)*(a*(R+P+J)) = a ∧
    (u+d+a+j)*((d+a)*(R+P)) = u+d+a ∧
    (2*m+j+d+a)*P = m*(R+P) := by
  refine ⟨?_,?_,?_⟩
  · linear_combination a*exit
  · linear_combination (u+d+a)*exit - (d+a)*stall
  · linear_combination prime

/-- Exact payback criterion across any finite sequence. W and T are
deployment work and duration, N counts scheduled probes, w and t are
unconditional means per probe and c is additional serial latency. -/
theorem paid_gain_iff {ι : Type} [Fintype ι] (W T N : ι → ℝ)
    (w t c b : ℝ) (pos : 0 < ∑ i, (T i + N i*(t+c))) :
    b < (∑ i, (W i + N i*w))/(∑ i, (T i + N i*(t+c))) ↔
    (∑ i, N i)*(b*(t+c)-w) < ∑ i, (W i - b*T i) := by
  rw [lt_div_iff₀ pos]
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib,
    ← Finset.sum_mul, ← Finset.mul_sum]
  constructor <;> intro h <;> linarith

/-- With gain at most g per non-probe interval and deficit b*(t+c)-w per
probe, a strict win implies the stated bound on probe weight. Interpreting
it as a share requires nonnegative counts and positive total count. -/
theorem probe_ceiling {ι : Type} [Fintype ι] (W T N M : ι → ℝ)
    {w t c b g : ℝ} (pos : 0 < ∑ i, (T i + N i*(t+c)))
    (cap : ∀ i, W i - b*T i ≤ M i*g)
    (cost : 0 < g+(b*(t+c)-w))
    (win : b < (∑ i, (W i + N i*w))/(∑ i, (T i + N i*(t+c)))) :
    (∑ i, N i) < ((∑ i, N i)+(∑ i, M i))*g/(g+(b*(t+c)-w)) := by
  have h := (paid_gain_iff W T N w t c b pos).mp win
  have u := Finset.sum_le_sum (s := Finset.univ) (fun i _ => cap i)
  rw [← Finset.sum_mul] at u
  rw [lt_div_iff₀ cost]
  linarith only [h,u]

/-- An absolute score check can retain the subset even if its sign
has changed. The margin includes the estimation error. -/
theorem check_signed {v estimate err threshold : ℝ}
    (fit : |estimate-v| ≤ err) (margin : threshold+err < |v|) :
    threshold < |estimate| := by
  have h : |v| ≤ |estimate| + |estimate-v| := by
    simpa only [sub_sub_cancel, abs_neg] using abs_sub estimate (estimate-v)
  linarith

/-- A zero-mean candidate is rejected by the same check if estimation
error is within threshold. -/
theorem check_null {estimate err threshold : ℝ}
    (fit : |estimate-(0:ℝ)| ≤ err) (h : err ≤ threshold) :
    ¬ threshold < |estimate| := by
  simp only [sub_zero] at fit
  exact not_lt.mpr (fit.trans h)

/-- Across a fixed decision history, a fraction f of deployments see
a reversal after probing. Work and time include the same probe cost
at either endpoint. The rate is a ratio of mixed totals. -/
theorem stale_limit {W T V U b f : ℝ}
    (good : b*T < W) (bad : V < b*U)
    (pos : 0 < (1-f)*T+f*U) :
    b < ((1-f)*W+f*V)/((1-f)*T+f*U) ↔
      f < (W-b*T)/((W-b*T)+(b*U-V)) := by
  rw [lt_div_iff₀ pos, lt_div_iff₀ (add_pos (sub_pos.mpr good) (sub_pos.mpr bad))]
  constructor <;> intro h <;> linarith

/-- A full store starts with zero drawdown. D records cumulative demand
minus work and may have signed increments. At each boundary, excess replenishment spills. -/
theorem drawdown_iff (D debt : ℕ → ℝ) (start : debt 0 = 0)
    (step : ∀ n, debt (n+1) = max 0 (debt n + (D (n+1) - D n)))
    (n : ℕ) (c : ℝ) :
    debt n ≤ c ↔ ∀ i ≤ n, D n - D i ≤ c := by
  induction n generalizing c with
  | zero => simp [start]
  | succ n ih =>
    rw [step, max_le_iff, ← le_sub_iff_add_le, ih]
    constructor
    · rintro ⟨h0,h⟩ i hi
      rcases Nat.eq_or_lt_of_le hi with he | hl
      · rw [he, sub_self]; exact h0
      · linarith only [h i (Nat.le_of_lt_succ hl)]
    · intro h
      refine ⟨by simpa using h (n+1) le_rfl, ?_⟩
      intro i hi
      linarith only [h i (Nat.le_succ_of_le hi)]

/-- Uniform service over an arbitrary horizon is equivalent to covering
the net loss on every contiguous interval of the chosen clock. -/
theorem sustainable_iff (D debt : ℕ → ℝ) (start : debt 0 = 0)
    (step : ∀ n, debt (n+1) = max 0 (debt n + (D (n+1) - D n)))
    (c : ℝ) :
    (∀ n, debt n ≤ c) ↔ ∀ n, ∀ i ≤ n, D n - D i ≤ c :=
  forall_congr' fun n => drawdown_iff D debt start step n c

/-- A repeated probe loss a followed by gain g fits a full buffer c
forever if a fits and deployment pays the loss back each time. -/
theorem repeated_service (debt : ℕ → ℝ) {a g c : ℝ}
    (start : debt 0 = 0) (cost : 0 ≤ a) (fits : a ≤ c) (pay : a ≤ g)
    (probe : ∀ n, debt (2*n+1) = max 0 (debt (2*n)+a))
    (use : ∀ n, debt (2*n+2) = max 0 (debt (2*n+1)-g)) :
    ∀ n, debt (2*n) = 0 ∧ debt (2*n+1) ≤ c := by
  have aux : ∀ n, debt (2*n) = 0 := by
    intro n
    induction n with
    | zero => simpa using start
    | succ n ih =>
      rw [Nat.mul_succ, use, probe, ih, zero_add, max_eq_right cost,
        max_eq_left (sub_nonpos.mpr pay)]
  intro n
  refine ⟨aux n, ?_⟩
  rw [probe, aux, zero_add, max_eq_right cost]
  exact fits

/-- For strictly increasing cumulative time, every nonempty window
imposes its own ceiling on the demand rate. -/
theorem service_rate_iff (T W debt : ℕ → ℝ) (b c : ℝ) (hc : 0 ≤ c)
    (clock : StrictMono T) (start : debt 0 = 0)
    (step : ∀ n, debt (n+1) = max 0 (debt n +
      ((b*T (n+1)-W (n+1))-(b*T n-W n)))) :
    (∀ n, debt n ≤ c) ↔
      ∀ n, ∀ i < n, b ≤ (W n-W i+c)/(T n-T i) := by
  rw [sustainable_iff (fun n => b*T n-W n) debt start step c]
  constructor
  · intro h n i hi
    rw [le_div_iff₀ (sub_pos.mpr (clock hi))]
    linarith only [h n i hi.le]
  · intro h n i hi
    rcases Nat.eq_or_lt_of_le hi with he | hl
    · simpa [he] using hc
    · have u := (le_div_iff₀ (sub_pos.mpr (clock hl))).mp (h n i hl)
      linarith only [u]

/-- For the same two phases, omitting the internal boundary can only
hide a required refill, even when starting partially depleted. -/
theorem coarse_debt_le (d a g : ℝ) :
    max 0 (d+(a+g)) ≤ max 0 (max 0 (d+a)+g) := by
  apply max_le_max le_rfl
  rw [← add_assoc]
  exact add_le_add_left (le_max_right _ _) _

/-- If repeating one cycle adds no deficit, no longer window can
exceed the largest loss over a single cycle, including wraparound. -/
theorem cycle_extension (D : ℕ → ℝ) {p : ℕ} (hp : 0 < p)
    (net : ∀ n, D (n+p) ≤ D n) {c : ℝ}
    (short : ∀ i k, k ≤ p → D (i+k)-D i ≤ c) :
    ∀ i k, D (i+k)-D i ≤ c := by
  intro i k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    by_cases h : k ≤ p
    · exact short i k h
    · have a := ih (k-p) (by omega)
      have b := net (i+(k-p))
      rw [show i+(k-p)+p = i+k by omega] at b
      linarith only [a,b]

/-- Reserve transfer between two clocks on the same decisions.
If cumulative deficit error stays in [lo,hi], window losses change by
at most hi-lo. A common offset therefore costs no reserve. -/
theorem service_transfer (D E debt actual : ℕ → ℝ)
    (s : debt 0 = 0) (t : actual 0 = 0)
    (d : ∀ n, debt (n+1) = max 0 (debt n + (D (n+1)-D n)))
    (e : ∀ n, actual (n+1) = max 0 (actual n + (E (n+1)-E n)))
    {c lo hi : ℝ} (plan : ∀ n, debt n ≤ c)
    (band : ∀ n, lo ≤ E n-D n ∧ E n-D n ≤ hi) :
    ∀ n, actual n ≤ c+(hi-lo) := by
  apply (sustainable_iff E actual t e _).mpr
  intro n i h
  have w := (sustainable_iff D debt s d c).mp plan n i h
  linarith only [w,(band n).2,(band i).1]

/-- Equal final totals alone cannot control an intermediate shortfall. -/
theorem equal_totals_gap (a : ℝ) (ha : 0 < a) :
    ∃ D E : ℕ → ℝ, D 0 = E 0 ∧ D 2 = E 2 ∧
      (∀ i n, D n-D i ≤ 0) ∧ E 1-E 0 = a ∧ E 1 > E 0 := by
  refine ⟨fun _ => 0, fun n => if n = 1 then a else 0, ?_⟩
  simp [ha]

/-- Sharing usable output needs no more total storage than separate
stores on the same histories. Transfers are immediate and lossless. -/
theorem pooled_service {ι : Type} [Fintype ι] (D debt : ι → ℕ → ℝ)
    (pooled : ℕ → ℝ) (c : ι → ℝ)
    (start : ∀ j, debt j 0 = 0)
    (step : ∀ j n, debt j (n+1) = max 0 (debt j n+(D j (n+1)-D j n)))
    (ok : ∀ j n, debt j n ≤ c j)
    (init : pooled 0 = 0)
    (update : ∀ n, pooled (n+1) = max 0 (pooled n+
      ((∑ j, D j (n+1))-(∑ j, D j n)))) :
    ∀ n, pooled n ≤ ∑ j, c j := by
  apply (sustainable_iff (fun n => ∑ j, D j n) pooled init update _).mpr
  intro n i h
  simp only [← Finset.sum_sub_distrib]
  exact Finset.sum_le_sum fun j _ =>
    (sustainable_iff (D j) (debt j) (start j) (step j) (c j)).mp (ok j) n i h

/-- The full sum is needed on a window precisely when every group
simultaneously incurs its own maximal loss on that same window. -/
theorem common_window {ι : Type} [Fintype ι] (loss cap : ι → ℝ)
    (bound : ∀ i, loss i ≤ cap i) :
    (∑ i, loss i) = (∑ i, cap i) ↔ ∀ i, loss i = cap i := by
  constructor
  · intro h i
    by_contra ne
    have lt : ∑ j, loss j < ∑ j, cap j := Finset.sum_lt_sum
      (fun j _ => bound j) ⟨i,Finset.mem_univ i,lt_of_le_of_ne (bound i) ne⟩
    exact lt.ne h
  · intro h
    simp only [h]

/-- A local change of convention negates the cue score. Testing its
magnitude and choosing its local sign commutes with that reversal. -/
theorem local_convention (v h : ℝ) :
    (h < |-v| ↔ h < |v|) ∧ (-v)*(-1) = v := by simp

/-- Index only the selected inputs. Complementing any one of them
negates the entire signed credit sum, for arbitrary empirical weights. -/
theorem reverse_credit (k : Fin n) (credit : (Fin n → Bool) → ℝ) :
    (∑ b, if bitParity (flipAt b k) = 0 then credit b else -credit b) =
    -(∑ b, if bitParity b = 0 then credit b else -credit b) := by
  rw [← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro b _
  have cases2 : ∀ z : ZMod 2, z = 0 ∨ z = 1 := by decide
  rw [bitParity_flipAt]
  rcases cases2 (bitParity b) with h | h <;>
    simp [h, show (1:ZMod 2)+1 = 0 by decide]

/-- Each receiver's gain is relative to doing its own search.
When payment is transferable, equal improvement for the source and
each receiver is feasible precisely when joint surplus is positive. -/
theorem sharing_contract {ι : Type} [Fintype ι] (gain : ι → ℝ) (cost : ℝ) :
    cost < ∑ i, gain i ↔ ∃ fee : ι → ℝ, ∃ s : ℝ,
      0 < s ∧ (∑ i, fee i) - cost = s ∧ ∀ i, gain i - fee i = s := by
  constructor
  · intro h
    let s := ((∑ i, gain i)-cost)/((Fintype.card ι : ℝ)+1)
    have hp : 0 < (Fintype.card ι : ℝ)+1 := by positivity
    have hs : s*((Fintype.card ι : ℝ)+1) = (∑ i, gain i)-cost :=
      div_mul_cancel₀ _ hp.ne'
    refine ⟨fun i => gain i-s,s,div_pos (sub_pos.mpr h) hp,?_,fun i => by ring⟩
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    linarith only [hs]
  · rintro ⟨fee,s,hp,hf,hr⟩
    have h := Finset.sum_le_sum (s := Finset.univ)
      (fun i _ => (show fee i ≤ gain i by linarith only [hr i,hp]))
    linarith only [h,hp,hf]

/-- When no one can be paid to receive, a common per-recipient fee
must cover the sender's per-recipient delay and fit every local gain. -/
theorem common_fee {ι : Type} [Fintype ι] [Nonempty ι] (gain : ι → ℝ)
    (cost : ℝ) :
    (∃ fee : ℝ, cost < fee ∧ ∀ i, fee < gain i) ↔ ∀ i, cost < gain i := by
  constructor
  · rintro ⟨fee,h,g⟩ i
    exact h.trans (g i)
  · intro h
    obtain ⟨i,_,hi⟩ := Finset.exists_min_image Finset.univ gain Finset.univ_nonempty
    obtain ⟨fee,hf,hg⟩ := exists_between (h i)
    exact ⟨fee,hf,fun j => hg.trans_le (hi j (Finset.mem_univ j))⟩

/-- Homogeneous receivers and a single fee. The sender and each
receiver can beat both local search and abstention exactly when the
better outside options leave an open interval of fees. C is sender
cost per message, S is private search gain over abstention, R is
recipient gain over abstention and P its private alternative. -/
theorem participation_band {k C S R P : ℝ} (hk : 0 < k) :
    (∃ f : ℝ, max 0 S < S+k*(f-C) ∧ max 0 P < R-f) ↔
      C + (max 0 S-S)/k < R-max 0 P := by
  have h (f : ℝ) : max 0 S < S+k*(f-C) ↔ C+(max 0 S-S)/k < f := by
    rw [add_comm C, ← lt_sub_iff_add_lt, div_lt_iff₀ hk]
    constructor <;> intro h <;> linarith
  constructor
  · rintro ⟨f,a,b⟩
    exact (h f |>.mp a).trans (by linarith)
  · intro a
    obtain ⟨f,lo,hi⟩ := exists_between a
    exact ⟨f,(h f).mpr lo,by linarith⟩

/-- In a symmetric lottery one sender and k receivers exchange fees.
Total realised credit changes only by the communication delay. -/
theorem lottery_total {ι : Type} [Fintype ι] (gain : ι → ℝ) (s f c : ℝ) :
    s + (Fintype.card ι : ℝ)*(f-c) + (∑ i, (gain i-f)) =
      s + (∑ i, gain i) - (Fintype.card ι : ℝ)*c := by
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  ring

/-- With equal role chances and common payoffs, an entrant prefers
the lottery to both outside options precisely above this joint margin.
S is the private search payoff, R the receiver payoff before fees,
and A the payoff from sitting out. -/
theorem voluntary_entry {k S R A f c : ℝ} (hk : 0 ≤ k) :
    max A S < (S+k*(f-c)+k*(R-f))/(1+k) ↔
      (1+k)*(max A S-S) < k*(R-S-c) := by
  rw [lt_div_iff₀ (show 0 < 1+k by positivity)]
  constructor <;> intro h <;> linarith

/-- No strictly positive incentive to be the only entrant. The
first two entrants must overlap before sharing yields any benefit. -/
theorem singleton_entry (S R A f c : ℝ) :
    ¬ max A S < (S+0*(f-c)+0*(R-f))/(1+0) := by
  rw [voluntary_entry (by norm_num : (0:ℝ) ≤ 0)]
  simp

/-- If private search loses to abstention but receipt after
communication costs wins, the number of other participants determines
whether it is worth entering the lottery. -/
theorem quorum {k S R A f c : ℝ} (hk : 0 ≤ k) (hs : S ≤ A)
    (hr : A < R-c) :
    max A S < (S+k*(f-c)+k*(R-f))/(1+k) ↔
      (A-S)/(R-c-A) < k := by
  rw [voluntary_entry hk, max_eq_left hs, div_lt_iff₀ (sub_pos.mpr hr)]
  constructor <;> intro h <;> linarith


section Service
variable {X A S : Type}

/-- Drawdowns attainable at a hidden state from any full start, along
finite histories of supported transitions. Loss is demand minus work. -/
inductive ReachDebt (K : A → X → X → ℝ) (loss : A → X → X → ℝ) : X → ℝ → Prop
  | start (x : X) : ReachDebt K loss x 0
  | next {a : A} {x y : X} {d : ℝ} : ReachDebt K loss x d → 0 < K a x y →
      ReachDebt K loss y (max 0 (d+loss a x y))

/-- A single bounded potential must work across all enabled actions.
Conversely the supremum of attainable drawdowns gives such a potential. -/
theorem common_reserve_iff (K loss : A → X → X → ℝ) (C : ℝ) :
    (∀ x d, ReachDebt K loss x d → d ≤ C) ↔
    ∃ p : X → ℝ, (∀ x, 0 ≤ p x ∧ p x ≤ C) ∧
      ∀ a x y, 0 < K a x y → p x + loss a x y ≤ p y := by
  constructor
  · intro safe
    let D := fun x => {d | ReachDebt K loss x d}
    have ne (x) : (D x).Nonempty := ⟨0,ReachDebt.start x⟩
    have bd (x) : BddAbove (D x) := ⟨C,fun _ h => safe x _ h⟩
    refine ⟨fun x => sSup (D x),fun x =>
      ⟨le_csSup (bd x) (ReachDebt.start x),csSup_le (ne x) (fun d h => safe x d h)⟩,?_⟩
    intro a x y h
    apply (le_sub_iff_add_le).mp
    apply csSup_le (ne x)
    intro d hd
    rw [le_sub_iff_add_le]
    exact (le_max_right _ _).trans (le_csSup (bd y) (ReachDebt.next hd h))
  · rintro ⟨p,bound,step⟩ x d reached
    suffices d ≤ p x from this.trans (bound x).2
    induction reached with
    | start x => exact (bound x).1
    | @next a x y d _ h ih =>
      exact max_le (bound y).1 ((add_le_add_left ih _).trans (step a x y h))

/-- Exact functional identity for two demands at once. The reader
can run any finite feedback test. Service must survive every finite
supported history, including arbitrary switches between actions. -/
theorem functional_identity_iff [Fintype X] [Fintype S]
    (read : X → S) (K loss : A → X → X → ℝ) (M : A → S → S → ℝ) (C : ℝ) :
    ((∀ (choose : List S → A) (score : List S → ℝ) n history x,
      recordScore read K choose score n history x =
      recordScore id M choose score n history (read x)) ∧
      (∀ x d, ReachDebt K loss x d → d ≤ C)) ↔
    ((∀ a x (f : S → ℝ), ∑ y, K a x y * f (read y) =
      ∑ s, M a (read x) s * f s) ∧
      ∃ p : X → ℝ, (∀ x, 0 ≤ p x ∧ p x ≤ C) ∧
        ∀ a x y, 0 < K a x y → p x + loss a x y ≤ p y) := by
  exact and_congr (adaptive_record_iff read K M) (common_reserve_iff K loss C)

/-- Two individually permitted moves can together defeat every
finite reserve. The same readout may label both endpoints. -/
theorem switch_obstruction {K loss : A → X → X → ℝ} {a b : A} {x y : X}
    (go : 0 < K a x y) (back : 0 < K b y x)
    (drain : 0 < loss a x y + loss b y x) (C : ℝ) :
    ¬ ∀ z d, ReachDebt K loss z d → d ≤ C := by
  intro safe
  obtain ⟨p,_,step⟩ := (common_reserve_iff K loss C).mp safe
  linarith only [step a x y go,step b y x back,drain]

/-- On a supported run, a shared potential bounds every cumulative
deficit window by its endpoint value, even along a feedback policy. -/
theorem service_windows (K loss : A → X → X → ℝ)
    (p : X → ℝ) (nonneg : ∀ x, 0 ≤ p x)
    (edge : ∀ a x y, 0 < K a x y → p x + loss a x y ≤ p y)
    (x : ℕ → X) (a : ℕ → A) (D debt : ℕ → ℝ)
    (support : ∀ n, 0 < K (a n) (x n) (x (n+1)))
    (losses : ∀ n, D (n+1)-D n = loss (a n) (x n) (x (n+1)))
    (start : debt 0 = 0)
    (step : ∀ n, debt (n+1) = max 0 (debt n + (D (n+1)-D n))) :
    ∀ n, ∀ i ≤ n, D n-D i ≤ p (x n) := by
  intro n
  apply (drawdown_iff D debt start step n _).mp
  induction n with
  | zero => rw [start]; exact nonneg _
  | succ n ih =>
    rw [step,losses]
    exact max_le (nonneg _) ((add_le_add_left ih _).trans (edge _ _ _ (support n)))

/-- If every transition into a renewal state costs at most C, every
transition out repays at least C, and no supported transition that keeps
the label has a net loss, a binary state label suffices for a common
potential. No bound is imposed on turnover count. -/
theorem alternating_service (K loss : A → X → X → ℝ) (renew : X → Bool)
    {C : ℝ} (hc : 0 ≤ C)
    (enter : ∀ a x y, 0 < K a x y → renew x = false → renew y = true → loss a x y ≤ C)
    (exit : ∀ a x y, 0 < K a x y → renew x = true → renew y = false → loss a x y ≤ -C)
    (stay : ∀ a x y, 0 < K a x y → renew x = renew y → loss a x y ≤ 0) :
    ∀ z d, ReachDebt K loss z d → d ≤ C := by
  apply (common_reserve_iff K loss C).mpr
  refine ⟨fun x => if renew x then C else 0,fun x => ?_,?_⟩
  · cases hx : renew x <;> simp [hx,hc]
  · intro a x y h
    cases hx : renew x <;> cases hy : renew y <;> simp only [hx,hy,Bool.false_eq_true,
      ite_false,ite_true,zero_add]
    · exact stay a x y h (hx.trans hy.symm)
    · exact enter a x y h hx hy
    · linarith only [exit a x y h hx hy]
    · linarith only [stay a x y h (hx.trans hy.symm)]

/-- The state remembers the previous context. Every next context is
possible. Changing the chosen partner consumes a fixed amount of work. -/
def handoverLoss {B : Type} [DecidableEq B] (pick : X → B)
    (s : X → ℝ) (c : ℝ) (_ : Unit) (i j : X) : ℝ :=
  (if pick i = pick j then 0 else c) - s j

/-- Assume each context has an alternative choosing a different partner.
Single contexts and pairs with distinct choices suffice for arbitrary switches. -/
theorem handover_iff {B : Type} [DecidableEq B] (pick : X → B)
    (s : X → ℝ) (c C : ℝ) (cap : 0 ≤ C)
    (alt : ∀ i, ∃ j, pick j ≠ pick i) :
    (∀ x d, ReachDebt (fun (_ : Unit) (_ _ : X) => 1)
      (handoverLoss pick s c) x d → d ≤ C) ↔
    (∀ i, 0 ≤ s i ∧ c - s i ≤ C) ∧
      ∀ i j, pick i ≠ pick j → 2*c ≤ s i + s j := by
  rw [common_reserve_iff]
  constructor
  · rintro ⟨p,bd,h⟩
    have step (i j : X) := h () i j (by norm_num)
    unfold handoverLoss at step
    constructor
    · intro i
      obtain ⟨j,hj⟩ := alt i
      have a := step i i
      have b := step j i
      rw [ite_eq_left rfl] at a
      rw [ite_eq_right hj] at b
      constructor <;> linarith [(bd i).2,(bd j).1]
    · intro i j hne
      have a := step i j
      have b := step j i
      rw [ite_eq_right hne] at a
      rw [ite_eq_right (Ne.symm hne)] at b
      linarith
  · rintro ⟨bd,pair⟩
    refine ⟨fun i => max 0 (c-s i),fun i =>
      ⟨le_max_left _ _,max_le cap (bd i).2⟩,?_⟩
    intro _ i j _
    dsimp only [handoverLoss]
    have lo := le_max_left (0 : ℝ) (c-s j)
    have hi := le_max_right (0 : ℝ) (c-s j)
    split
    · rcases le_total 0 (c-s i) with h|h
      · rw [max_eq_right h]; linarith [(bd i).1]
      · rw [max_eq_left h]; linarith [(bd j).1]
    · rename_i hne
      rcases le_total 0 (c-s i) with h|h
      · rw [max_eq_right h]; linarith [pair i j hne]
      · rw [max_eq_left h]; linarith

end Service

/-- Compare the mass matched before and after grouping contacts.
The excess retained at the coarser scale is exactly the smaller of
the gains and losses inside this group. No stationarity is assumed. -/
theorem contact_compensation {ι : Type} [Fintype ι] (x y : ι → ℝ) :
    min (∑ i, x i) (∑ i, y i) - (∑ i, min (x i) (y i)) =
      min (∑ i, max 0 (x i-y i)) (∑ i, max 0 (y i-x i)) := by
  have part (a b : ℝ) : a-min a b = max 0 (a-b) := by
    rcases le_total a b with h|h
    · rw [min_eq_left h, max_eq_left (sub_nonpos.mpr h), sub_self]
    · rw [min_eq_right h, max_eq_right (sub_nonneg.mpr h)]
  have split (a b c : ℝ) : min a b-c = min (a-c) (b-c) := by
    rcases le_total a b with h|h
    · rw [min_eq_left h, min_eq_left (by linarith : a-c ≤ b-c)]
    · rw [min_eq_right h, min_eq_right (by linarith : b-c ≤ a-c)]
  rw [split, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
  congr 1
  · exact Finset.sum_congr rfl fun i _ => part _ _
  · exact Finset.sum_congr rfl fun i _ => by rw [min_comm]; exact part _ _

end
/-- First-exit equations have at most one solution if every interior
state can move with positive weight to a strictly lower rank. For
renewal, rank counts initial tenures that have not yet ended. -/
theorem renewal_unique {X : Type} [Fintype X] (rank : X → ℕ)
    (K : X → X → ℝ) (f g : X → ℝ) (nonneg : ∀ x y, 0 ≤ K x y)
    (step : ∀ x, f x = g x ∨
      ((∑ y, K x y) = 1 ∧
       f x = ∑ y, K x y * f y ∧ g x = ∑ y, K x y * g y ∧
       ∃ y, 0 < K x y ∧ rank y < rank x)) : f = g := by
  classical
  have peak (d : X → ℝ) (eq : ∀ x, d x = f x - g x ∨ d x = g x - f x)
      (harm : ∀ x, d x = ∑ y, K x y * d y ∨ d x = 0) (x : X) : d x ≤ 0 := by
    obtain ⟨z,_,hz⟩ := Finset.exists_max_image Finset.univ d
      ⟨x,Finset.mem_univ _⟩
    suffices d z ≤ 0 from (hz x (Finset.mem_univ _)).trans this
    by_contra! h
    obtain ⟨w,hw,hmin⟩ := Finset.exists_min_image
      (Finset.univ.filter (fun i => d i = d z)) rank
      ⟨z,Finset.mem_filter.mpr ⟨Finset.mem_univ _,rfl⟩⟩
    have ew := (Finset.mem_filter.mp hw).2
    rcases step w with same|⟨one,_,_,y,pos,lt⟩
    · rcases eq w with e|e <;> linarith
    have ey : d y < d z := lt_of_le_of_ne (hz y (Finset.mem_univ _))
      (fun he => (not_le_of_gt lt) (hmin y (Finset.mem_filter.mpr ⟨Finset.mem_univ _,he⟩)))
    rcases harm w with avg|zero
    · have strict : (∑ i, K w i * d i) < ∑ i, K w i * d z :=
        Finset.sum_lt_sum (fun i hi => mul_le_mul_of_nonneg_left (hz i hi) (nonneg w i))
          ⟨y,Finset.mem_univ _,mul_lt_mul_of_pos_left ey pos⟩
      rw [← Finset.sum_mul,one,one_mul,← avg,ew] at strict
      exact (lt_irrefl _) strict
    · linarith
  have diff (x : X) : f x - g x = ∑ y, K x y * (f y - g y) ∨ f x - g x = 0 := by
    rcases step x with e|⟨_,a,b,_⟩
    · exact Or.inr (sub_eq_zero.mpr e)
    · left
      simp only [mul_sub, Finset.sum_sub_distrib]
      exact congrArg₂ (· - ·) a b
  funext x
  have rev (z : X) : g z - f z = ∑ y, K z y * (g y - f y) ∨ g z - f z = 0 := by
    rcases diff z with h|h
    · left
      simpa only [← neg_sub (f _) (g _),mul_neg,Finset.sum_neg_distrib] using
        congrArg Neg.neg h
    · right; linarith
  exact le_antisymm (sub_nonpos.mp (peak (fun i => f i-g i) (fun _ => Or.inl rfl) diff x))
    (sub_nonpos.mp (peak (fun i => g i-f i) (fun _ => Or.inr rfl) rev x))

/-- Identity from three first-step equations. For the stochastic reading
assume 0 ≤ c ≤ b. Each unit leaves at total rate b, with shared shocks of rate c. q starts with two originals,
x with one original alone and y with that original and a replacement.
Emptying the assembly takes priority over finishing renewal. -/
theorem shared_departure {a b c q x y : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hc : c ≤ b)
    (both : (2*b-c)*q = 2*(b-c)*x)
    (single : (a+b)*x = a*y)
    (mixed : (2*b-c)*y = (b-c)*(1+x)) :
    q = 2*a*(b-c)^2 / ((2*b-c)*b*(a+2*b-c)) := by
  have h : 0 < 2*b-c := by linarith
  have k : 0 < a+2*b-c := by linarith
  apply (eq_div_iff (by positivity : (2*b-c)*b*(a+2*b-c) ≠ 0)).mpr
  linear_combination b*(a+2*b-c)*both + 2*(b-c)*(2*b-c)*single +
    2*(b-c)*a*mixed

end JointRenewal

#print axioms JointRenewal.omitted
#print axioms JointRenewal.signal_order
#print axioms JointRenewal.orientable
#print axioms JointRenewal.report_error_bound
#print axioms JointRenewal.straddle
#print axioms JointRenewal.cue_pair
#print axioms JointRenewal.joint_gain
#print axioms JointRenewal.probe_credit
#print axioms JointRenewal.completion_order
#print axioms JointRenewal.credit_direction
#print axioms JointRenewal.credit_separation
#print axioms JointRenewal.reversal_weight
#print axioms JointRenewal.old_weight
#print axioms JointRenewal.first_probe
#print axioms JointRenewal.paid_gain_iff
#print axioms JointRenewal.probe_ceiling
#print axioms JointRenewal.check_signed
#print axioms JointRenewal.check_null
#print axioms JointRenewal.stale_limit
#print axioms JointRenewal.drawdown_iff
#print axioms JointRenewal.sustainable_iff
#print axioms JointRenewal.repeated_service
#print axioms JointRenewal.service_rate_iff
#print axioms JointRenewal.coarse_debt_le
#print axioms JointRenewal.cycle_extension
#print axioms JointRenewal.service_transfer
#print axioms JointRenewal.equal_totals_gap
#print axioms JointRenewal.pooled_service
#print axioms JointRenewal.common_window
#print axioms JointRenewal.local_convention
#print axioms JointRenewal.reverse_credit
#print axioms JointRenewal.sharing_contract
#print axioms JointRenewal.common_fee
#print axioms JointRenewal.participation_band
#print axioms JointRenewal.lottery_total
#print axioms JointRenewal.voluntary_entry
#print axioms JointRenewal.singleton_entry
#print axioms JointRenewal.quorum
#print axioms JointRenewal.common_reserve_iff
#print axioms JointRenewal.functional_identity_iff
#print axioms JointRenewal.switch_obstruction
#print axioms JointRenewal.service_windows
#print axioms JointRenewal.alternating_service
#print axioms JointRenewal.handover_iff
#print axioms JointRenewal.contact_compensation
#print axioms JointRenewal.renewal_unique
#print axioms JointRenewal.shared_departure
