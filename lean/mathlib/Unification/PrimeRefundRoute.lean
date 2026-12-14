import Unification.PrimeSwitchWork

/-!
# Returning modes and the cost of a refund

In a frame moving with the bath we visit one cell per tick and change
only that cell. The address can follow any permutation orbit. A simple
path reads the initial data, while a return reads the previous output.
At a quarter turn every visit after the first recovers the previous
amplitude up to sign. Thus even a silent finite loop can behave
differently from a silent open path with the same local coupling.
-/
noncomputable section
namespace Unification.PrimeTransport.Exchange

open Real
variable {ι : Type} [DecidableEq ι] (α : ℝ) (j : ℕ → ι) (a : ℕ → ℝ) (u : ι → ℝ)

def cells : ℕ → ι → ℝ
  | 0 => u
  | k+1 => Function.update (cells k) (j k) (scatter α (a k, cells k (j k))).2

def incoming (k : ℕ) := cells α j a u k (j k)
def recovered (k : ℕ) := (scatter α (a k, incoming α j a u k)).1

theorem untouched (v : ι) {m n : ℕ} (hm : m ≤ n)
    (h : ∀ k, m ≤ k → k < n → v ≠ j k) :
    cells α j a u n v = cells α j a u m v := by
  induction n, hm using Nat.le_induction with
  | base => rfl
  | succ n hn ih =>
    rw [cells, Function.update_of_ne (h n hn (by omega))]
    exact ih (fun k hk hkn => h k hk (by omega))

theorem first_visit (n : ℕ) (h : ∀ k, k < n → j n ≠ j k) :
    incoming α j a u n = u (j n) :=
  untouched α j a u (j n) (Nat.zero_le n) (fun k _ hk => h k hk)

theorem fresh_input (hj : Function.Injective j) (n : ℕ) :
    incoming α j a u n = u (j n) :=
  first_visit α j a u n (fun _ hk he => (Nat.ne_of_gt hk) (hj he))

theorem fresh_summable (hj : Function.Injective j) (hu : Summable (fun v => u v ^ 2)) :
    Summable (fun k => incoming α j a u k ^ 2) := by
  simp_rw [fresh_input α j a u hj]
  exact hu.comp_injective hj

theorem next_visit {m n : ℕ} (hm : m < n) (he : j n = j m)
    (h : ∀ k, m < k → k < n → j n ≠ j k) :
    incoming α j a u n = (scatter α (a m, incoming α j a u m)).2 := by
  unfold incoming
  rw [untouched α j a u (j n) (show m+1 ≤ n from hm) h, he, cells,
    Function.update_self]

omit [DecidableEq ι] in
theorem orbit_repeat (e : Equiv.Perm ι) (v : ι) :
    Function.Injective (fun k : ℕ => e^[k] v) ↔ ∀ p : ℕ, 0 < p → e^[p] v ≠ v := by
  constructor
  · intro hi p hp he
    exact hp.ne' (hi (show e^[p] v = e^[0] v from he))
  · intro h m n he
    have aux : ∀ s t : ℕ, s < t → e^[s] v = e^[t] v → False := by
      intro s t hst ht
      apply h (t-s) (by omega)
      apply (e.injective.iterate s)
      rw [← Function.iterate_add_apply, Nat.add_sub_of_le hst.le, ht]
    exact le_antisymm (le_of_not_gt (fun hn => aux n m hn he.symm))
      (le_of_not_gt (fun hn => aux m n hn he))

theorem loop_feedback (e : Equiv.Perm ι) (v : ι) (p : ℕ) (hp : 0 < p)
    (he : e^[p] v = v) (hmin : ∀ l, 0 < l → l < p → e^[l] v ≠ v) (n : ℕ) :
    incoming α (fun k => e^[k] v) a u (n+p) =
      (scatter α (a n, incoming α (fun k => e^[k] v) a u n)).2 := by
  apply next_visit α _ a u (by omega : n < n+p)
  · simp only [Function.iterate_add_apply, he]
  intro k hnk hkp hk
  apply hmin (k-n) (by omega) (by omega)
  apply (e.injective.iterate n)
  simp only [Function.iterate_add_apply, he] at hk
  rw [← Function.iterate_add_apply, Nat.add_sub_of_le hnk.le, hk]

theorem loop_quarter_refund (e : Equiv.Perm ι) (v : ι) (p : ℕ) (hp : 0 < p)
    (he : e^[p] v = v) (hmin : ∀ l, 0 < l → l < p → e^[l] v ≠ v) (n : ℕ) :
    recovered (π/2) (fun k => e^[k] v) a u (n+p) = -a n := by
  rw [recovered, loop_feedback _ a u e v p hp he hmin n]
  simp [scatter]

theorem cell_balance (k : ℕ) (v : ι) :
    cells α j a u (k+1) v ^ 2 - cells α j a u k v ^ 2 =
      if v = j k then a k ^ 2 - recovered α j a u k ^ 2 else 0 := by
  by_cases he : v = j k
  · subst v
    rw [cells, Function.update_self, ite_eq_left rfl]
    have hb := scatter_energy α (a k, cells α j a u k (j k))
    unfold recovered incoming
    dsimp only at hb
    linarith
  · rw [cells, Function.update_of_ne he, ite_eq_right he, sub_self]

/-- Returning modes count once in the bath ledger even if they visit often. -/
theorem route_balance (n : ℕ) (s : Finset ι) (hs : ∀ k < n, j k ∈ s) :
    ∑ k ∈ Finset.range n, (a k ^ 2 - recovered α j a u k ^ 2) =
      ∑ v ∈ s, (cells α j a u n v ^ 2 - u v ^ 2) := by
  induction n with
  | zero => simp [cells]
  | succ n ih =>
    rw [Finset.sum_range_succ, ih (fun k hk => hs k (by omega))]
    have he : a n ^ 2 - recovered α j a u n ^ 2 =
        ∑ v ∈ s, (cells α j a u (n+1) v ^ 2 - cells α j a u n v ^ 2) := by
      simp only [cell_balance]
      simp [hs n (by omega)]
    rw [he, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro v _
    ring

def visited (n : ℕ) := (Finset.range n).image j

theorem occupied (A : ℝ) (ha : ∀ k, a k ^ 2 = A) (n : ℕ) (v : ι) :
    cells (π/2) j a (fun _ => 0) n v ^ 2 = if v ∈ visited j n then A else 0 := by
  induction n with
  | zero => simp [cells, visited]
  | succ n ih =>
    rw [cells, show visited j (n+1) = insert (j n) (visited j n) by
      simp [visited, Finset.range_add_one]]
    by_cases he : v = j n
    · subst v
      simp [scatter, ha]
    · rw [Function.update_of_ne he, ih]
      simp [he]

def spent (n : ℕ) := ∑ k ∈ Finset.range n,
  (a k ^ 2 - recovered (π/2) j a (fun _ => 0) k ^ 2)

/-- Exact net draw for a silent bath, for any pattern of returns. -/
theorem spent_eq (A : ℝ) (ha : ∀ k, a k ^ 2 = A) (n : ℕ) :
    spent j a n = (visited j n).card * A := by
  unfold spent
  induction n with
  | zero => simp [visited]
  | succ n ih =>
    rw [Finset.sum_range_succ, ih, ha n, recovered, incoming]
    simp only [scatter, cos_pi_div_two, sin_pi_div_two, zero_mul, one_mul, zero_sub, neg_sq]
    rw [occupied j a A ha n (j n), show visited j (n+1) = insert (j n) (visited j n) by
      simp [visited, Finset.range_add_one]]
    by_cases h : j n ∈ visited j n
    · simp [h, Finset.insert_eq_of_mem h]
    · rw [Finset.card_insert_of_notMem h, ite_eq_right h]
      push_cast
      ring

variable {d : ℕ} [NeZero d] (σ : ℝ) (x : ChannelBound.CubeRecord d) (i : Fin d)

theorem alternating_draw (n : ℕ)
    (hx : ∀ k : ℕ, let y := (ChannelBound.cubeShift d)^[k] x
      ((y 0 i).val = 0 ∧ (y 1 i).val = 1) ∨ ((y 0 i).val = 1 ∧ (y 1 i).val = 0)) :
    spent j (refundAmp σ x i) n = (visited j n).card *
      (stiffness σ (slots d (0,i)).val (slots d (-1,i)).val * π^2 / 16) := by
  apply spent_eq
  intro k
  rw [refund_sq, alternating_charge σ _ i (hx k)]

/-! ## Routing by the existing folded swaps

Carry a separate real bath amplitude at every site, scatter at zero,
then apply the same two permutations as the phase wire. This extra
amplitude is transported without rescaling. The original phase wire
alone does not assert that law.
-/
open PrimeOrbitStates Filter Topology

def wireBath (w : ℤ → ℝ) : ℕ → ℤ → ℝ
  | 0 => w
  | k+1 => fun l =>
    (Function.update (wireBath w k) 0
      (scatter α (a k, wireBath w k 0)).2) (firstPair (secondPair l))

variable (w : ℤ → ℝ)

theorem bath_step (k : ℕ) (l : ℤ) :
    wireBath α a w (k+1) l =
      Function.update (wireBath α a w k) 0
        (scatter α (a k, wireBath α a w k 0)).2 (l+1) := by
  simp only [wireBath, show firstPair (secondPair l) = l+1 by unfold firstPair secondPair; omega]

theorem bath_inward (k : ℕ) (l : ℤ) (hl : 0 ≤ l) :
    wireBath α a w k l = w (l+k) := by
  induction k generalizing l with
  | zero => simp [wireBath]
  | succ k ih =>
    rw [bath_step, Function.update_of_ne (by omega : l+1 ≠ 0), ih _ (by omega)]
    congr 1
    omega

theorem bath_fresh (k : ℕ) :
    wireBath α a w k 0 = incoming α (fun n => (n : ℤ)) a w k := by
  rw [bath_inward _ _ _ _ _ le_rfl, zero_add, fresh_input _ _ _ _ Nat.cast_injective]

theorem bath_escape (k m : ℕ) :
    wireBath α a w (k+1+m) (-(m:ℤ)-1) = (scatter α (a k, w k)).2 := by
  induction m with
  | zero =>
    simp only [Nat.add_zero, Nat.cast_zero, neg_zero, zero_sub]
    rw [bath_step, neg_add_cancel, Function.update_self, bath_inward _ _ _ _ _ le_rfl, zero_add]
  | succ m ih =>
    rw [← Nat.add_assoc, bath_step, Function.update_of_ne (by omega : -((m.succ:ℕ):ℤ)-1+1 ≠ 0),
      show -((m.succ:ℕ):ℤ)-1+1 = -(m:ℤ)-1 by omega, ih]

/-- Every nonzero emitted amplitude eventually exceeds any summable
time-independent bound on site energy. -/
theorem envelope_forces_silence (cap : ℤ → ℝ) (hs : Summable cap)
    (hb : ∀ k l, wireBath α a w k l ^ 2 ≤ cap l) (k : ℕ) :
    (scatter α (a k, w k)).2 = 0 := by
  have hi : Function.Injective (fun m : ℕ => -(m:ℤ)-1) := by
    intro m n h
    dsimp only at h
    omega
  have ht := (hs.comp_injective hi).tendsto_cofinite_zero.mono_left atTop_le_cofinite
  have he : (scatter α (a k, w k)).2 ^ 2 ≤ 0 := by
    apply le_of_tendsto_of_tendsto tendsto_const_nhds ht
    filter_upwards with m
    simpa only [Function.comp_apply, bath_escape] using hb (k+1+m) (-(m:ℤ)-1)
  exact sq_eq_zero_iff.mp (le_antisymm he (sq_nonneg _))

theorem prime_envelope (h : 1 < σ)
    (hb : ∀ k l, wireBath α a w k l ^ 2 ≤ weight σ (slots d (l,i)).val) (k : ℕ) :
    (scatter α (a k, w k)).2 = 0 := by
  have hi : Function.Injective (fun l : ℤ => (slots d (l,i)).val) := by
    intro l m he
    exact congrArg Prod.fst ((slots d).injective (Subtype.ext he))
  exact envelope_forces_silence α a w _ (((weight_summable_iff σ).mpr h).comp_injective hi) hb k

theorem capped_refund_frozen (h : 1 < σ) (ha : sin α ≠ 0)
    (hb : ∀ k l, wireBath α (refundAmp σ x i) (fun _ => 0) k l ^ 2 ≤
      weight σ (slots d (l,i)).val) (k : ℕ) :
    let y := (ChannelBound.cubeShift d)^[k] x
    (y 0 i).val = (y 1 i).val := by
  have he := prime_envelope α (refundAmp σ x i) σ i (fun _ => 0) h hb k
  simp only [scatter, mul_zero, add_zero, mul_eq_zero, or_iff_right ha] at he
  apply (charge_zero_iff σ _ i).mp
  rw [← refund_sq, he, zero_pow (by decide : 2 ≠ 0)]

/-! ## Escape at fixed action forces unbounded bare energy

The site labels need not appear in increasing order. Only finitely
many distinct primes have logarithm below any fixed cutoff. The
argument allows spreading over arbitrarily many modes.
-/

def logPrice (p : ℕ → Nat.Primes) (n : ℕ) := log (p n).val

theorem price_escape (p : ℕ → Nat.Primes) (hp : Function.Injective p) :
    Tendsto (logPrice p) atTop atTop := by
  have hi : Function.Injective (fun n => (p n).val) :=
    fun _ _ he => hp (Subtype.ext he)
  have ht := hi.tendsto_cofinite
  rw [Nat.cofinite_eq_atTop] at ht
  exact tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.comp ht)

theorem price_nonneg (p : ℕ → Nat.Primes) (n : ℕ) : 0 ≤ logPrice p n :=
  log_nonneg (by exact_mod_cast (p n).property.one_lt.le)

theorem escaping_action (p : ℕ → Nat.Primes) (hp : Function.Injective p)
    (f : ℕ → ℕ → ℝ) (hf : ∀ t n, 0 ≤ f t n)
    (hs : ∀ t, Summable (f t))
    (he : ∀ t, Summable (fun n => logPrice p n * f t n))
    {M : ℝ} (hm : 0 < M) (hb : ∀ t, M ≤ ∑' n, f t n)
    (hl : ∀ n, Tendsto (fun t => f t n) atTop (𝓝 0)) :
    Tendsto (fun t => ∑' n, logPrice p n * f t n) atTop atTop := by
  apply tendsto_atTop.2
  intro B
  let R := |B| / (M/2)
  have hr : 0 ≤ R := by unfold R; positivity
  obtain ⟨N,hN⟩ := eventually_atTop.1 ((price_escape p hp).eventually (eventually_ge_atTop R))
  have small : Tendsto (fun t => ∑ n ∈ Finset.range N, f t n) atTop (𝓝 0) := by
    simpa using tendsto_finsetSum (Finset.range N) (fun n _ => hl n)
  filter_upwards [small.eventually_lt_const (half_pos hm)] with t ht
  have mass := hb t
  rw [← (hs t).sum_add_tsum_nat_add N] at mass
  have htail : M/2 ≤ ∑' j, f t (j+N) := by linarith
  have hx : Summable (fun j => f t (j+N)) := (summable_nat_add_iff N).mpr (hs t)
  have hy : Summable (fun j => logPrice p (j+N) * f t (j+N)) :=
    (summable_nat_add_iff N).mpr (he t)
  calc
    B ≤ R * (M/2) := by
      unfold R
      rw [div_mul_cancel₀ _ (half_pos hm).ne']
      exact le_abs_self B
    _ ≤ R * ∑' j, f t (j+N) := mul_le_mul_of_nonneg_left htail hr
    _ = ∑' j, R * f t (j+N) := by rw [tsum_mul_left]
    _ ≤ ∑' j, logPrice p (j+N) * f t (j+N) :=
      (hx.mul_left R).tsum_le_tsum (fun j =>
        mul_le_mul_of_nonneg_right (hN _ (Nat.le_add_left _ _)) (hf t _)) hy
    _ ≤ ∑' j, logPrice p j * f t j := by
      rw [← (he t).sum_add_tsum_nat_add N]
      exact le_add_of_nonneg_left (Finset.sum_nonneg fun j _ =>
        mul_nonneg (price_nonneg p j) (hf t j))

/-- A single nonzero output already forces the energy of that
travelling cell to diverge, regardless of all other emissions. -/
theorem emitted_energy (k : ℕ) (hn : (scatter α (a k, w k)).2 ≠ 0) :
    Tendsto (fun m : ℕ => log (slots d (-(m:ℤ)-1,i)).val *
      wireBath α a w (k+1+m) (-(m:ℤ)-1) ^ 2) atTop atTop := by
  simp_rw [bath_escape]
  have hi : Function.Injective (fun m : ℕ => slots d (-(m:ℤ)-1,i)) := by
    intro l r h
    have h' := congrArg Prod.fst ((slots d).injective h)
    dsimp only at h'
    omega
  exact (price_escape _ hi).atTop_mul_const (sq_pos_of_ne_zero hn)

/-! ## A conservative two-mode comparison

Keep one unit of action in total and excess energy E above the base
frequency. Solving both conservation equations fixes the action of
the high mode uniquely. This gives states, without specifying any
dynamics that would connect them.
-/

def carried (ω E ν : ℝ) := E / (ν - ω)

theorem split_unique (ω E ν y : ℝ) (h : ω < ν) :
    ω * (1-y) + ν * y = ω + E ↔ y = carried ω E ν := by
  rw [carried, eq_div_iff (sub_pos.mpr h).ne']
  constructor <;> intro he <;> linarith

theorem split_physical (ω E ν : ℝ) (hE : 0 < E) (h : ω + E ≤ ν) :
    0 < carried ω E ν ∧ carried ω E ν ≤ 1 ∧
    ω * (1 - carried ω E ν) + ν * carried ω E ν = ω + E := by
  have hp : ω < ν := by linarith
  have hd := sub_pos.mpr hp
  refine ⟨div_pos hE hd, (div_le_iff₀ hd).mpr ?_, (split_unique ω E ν _ hp).mpr rfl⟩
  linarith

theorem conservative_escape (p : ℕ → Nat.Primes) (hp : Function.Injective p)
    (ω E : ℝ) (hE : 0 < E) :
    let y := fun n => carried ω E (logPrice p n)
    (∀ᶠ n in atTop, 0 < y n ∧ y n ≤ 1 ∧
      ω * (1 - y n) + logPrice p n * y n = ω + E) ∧
    Tendsto y atTop (𝓝 0) ∧
    Tendsto (fun n => logPrice p n * y n) atTop (𝓝 E) := by
  intro y
  have ht := price_escape p hp
  have he := (ht.eventually (eventually_ge_atTop (ω + E))).mono
    (fun n hn => split_physical ω E _ hE hn)
  have hz : Tendsto y atTop (𝓝 0) := by
    have hd : Tendsto (fun n => logPrice p n - ω) atTop atTop := by
      apply tendsto_atTop.2
      intro b
      filter_upwards [ht.eventually (eventually_ge_atTop (b+ω))] with n hn
      exact le_sub_iff_add_le.mpr hn
    exact (tendsto_const_nhds (x := E)).div_atTop hd
  refine ⟨he, hz, ?_⟩
  have hv : Tendsto (fun n => E + ω * y n) atTop (𝓝 E) := by
    simpa using (hz.const_mul ω).const_add E
  apply hv.congr'
  filter_upwards [he] with n hn
  change E + ω * carried ω E (logPrice p n) = logPrice p n * carried ω E (logPrice p n)
  linarith only [hn.2.2]

end Unification.PrimeTransport.Exchange

#print axioms Unification.PrimeTransport.Exchange.untouched
#print axioms Unification.PrimeTransport.Exchange.first_visit
#print axioms Unification.PrimeTransport.Exchange.fresh_input
#print axioms Unification.PrimeTransport.Exchange.fresh_summable
#print axioms Unification.PrimeTransport.Exchange.next_visit
#print axioms Unification.PrimeTransport.Exchange.orbit_repeat
#print axioms Unification.PrimeTransport.Exchange.loop_feedback
#print axioms Unification.PrimeTransport.Exchange.loop_quarter_refund
#print axioms Unification.PrimeTransport.Exchange.cell_balance
#print axioms Unification.PrimeTransport.Exchange.route_balance
#print axioms Unification.PrimeTransport.Exchange.occupied
#print axioms Unification.PrimeTransport.Exchange.spent_eq
#print axioms Unification.PrimeTransport.Exchange.alternating_draw
#print axioms Unification.PrimeTransport.Exchange.bath_step
#print axioms Unification.PrimeTransport.Exchange.bath_inward
#print axioms Unification.PrimeTransport.Exchange.bath_fresh
#print axioms Unification.PrimeTransport.Exchange.bath_escape
#print axioms Unification.PrimeTransport.Exchange.envelope_forces_silence
#print axioms Unification.PrimeTransport.Exchange.prime_envelope
#print axioms Unification.PrimeTransport.Exchange.capped_refund_frozen
#print axioms Unification.PrimeTransport.Exchange.price_escape
#print axioms Unification.PrimeTransport.Exchange.price_nonneg
#print axioms Unification.PrimeTransport.Exchange.escaping_action
#print axioms Unification.PrimeTransport.Exchange.emitted_energy
#print axioms Unification.PrimeTransport.Exchange.split_unique
#print axioms Unification.PrimeTransport.Exchange.split_physical
#print axioms Unification.PrimeTransport.Exchange.conservative_escape
