import Unification.ShearPrimeRecord
import Unification.CyclicTimeRecord

/-! # Connected weights of time records with finite energy degeneracies

A state of the positive bare ladder has energy log k. A sector with shift
log m gives label n = m k. The trace counts all states with that label, and
the support record counts each occupied label once. Both records are then
passed to the same proper-divisor recursion for the negative logarithmic
derivative. -/

namespace Unification.TimeRecordWeights

open scoped BigOperators

/-- Equal summed energies are precisely equal multiplicative labels. -/
theorem energy_label {m k n : ℕ} (hm : 0 < m) (hk : 0 < k) (hn : 0 < n) :
    Real.log n = Real.log m + Real.log k ↔ n = m*k := by
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  rw [← Real.log_mul hm'.ne' hk'.ne']
  constructor
  · intro h
    have e := congrArg Real.exp h
    rw [Real.exp_log hn', Real.exp_log (mul_pos hm' hk')] at e
    exact_mod_cast e
  · rintro rfl
    rw [Nat.cast_mul]

/-- One state at each positive label in the bare ladder. -/
def bare (n : ℕ) : ℕ := if n = 0 then 0 else 1

/-- The basis trace reads the actual counted energy degeneracy of the dressed gas. -/
def full : ℕ → ℕ
  | 0 => 0
  | n + 1 => CyclicTimeRecord.dressedMultiplicity n.succPNat

/-- A frequency-resolved record keeps one copy of each occupied level. -/
def support (w : ℕ → ℕ) (n : ℕ) : ℕ := if w n = 0 then 0 else 1

theorem bare_pos {n : ℕ} (hn : 0 < n) : bare n = 1 := by
  simp [bare, hn.ne']

theorem full_pos {n : ℕ} (hn : 0 < n) :
    full n = 1 + (if 16 ∣ n then 10 else 0) + (if 256 ∣ n then 16 else 0) := by
  cases n with
  | zero => omega
  | succ m =>
    rw [full, CyclicTimeRecord.dressedMultiplicity_eq m.succPNat, Nat.succPNat_coe]

theorem support_full : support full = bare := by
  funext n
  obtain rfl | hn := Nat.eq_zero_or_pos n
  · simp [support, full, bare]
  · rw [bare_pos hn, support, full_pos hn]
    split_ifs <;> omega

private theorem full_nonempty (n : ℕ+) : 0 < full n := by
  obtain ⟨m, hm⟩ := n
  change 0 < full m
  rw [full_pos hm]
  omega

/-- The full basis trace and a unit preparation on one line per occupied level
have the two input weight functions used below, for every finite set of labels. -/
theorem observed_weights {α : Type*} [Fintype α] (label : α → ℕ+) (t : ℝ) :
    CyclicTimeRecord.basisTrace label (fun a => full (label a)) t =
      ∑ a, (full (label a) : ℂ) * ShearClockGenerator.phase (Real.log (label a : ℝ)) t ∧
    CyclicTimeRecord.returnSignal label
      (CyclicTimeRecord.prepareOne (fun a => full_nonempty (label a)) (fun _ => 1)) t =
      ∑ a, (support full (label a) : ℂ) * ShearClockGenerator.phase (Real.log (label a : ℝ)) t := by
  constructor
  · exact CyclicTimeRecord.trace_weights _ _ _
  · have hb (a : α) : bare (label a) = 1 := by
      obtain ⟨m, hm⟩ := label a
      exact bare_pos hm
    simp [CyclicTimeRecord.spectral_weights, support_full, hb]

/-- The same recursion as the finite shear readout, with arbitrary input counts. -/
noncomputable def connected (w : ℕ → ℕ) (n : ℕ) : ℝ :=
  (w n : ℝ) * Real.log n -
    ∑ d ∈ n.properDivisors.attach, connected w d.val * (w (n / d.val) : ℝ)
termination_by n
decreasing_by exact (Nat.mem_properDivisors.mp d.property).2

theorem connected_eq (w : ℕ → ℕ) (n : ℕ) :
    connected w n = (w n : ℝ) * Real.log n -
      ∑ d ∈ n.properDivisors, connected w d * (w (n / d) : ℝ) := by
  rw [connected]
  rw [← Finset.sum_attach n.properDivisors (fun d => connected w d * (w (n / d) : ℝ))]

/-- The recovered weights satisfy the complete Dirichlet convolution equation. -/
theorem convolution (w : ℕ → ℕ) (h₁ : w 1 = 1) {n : ℕ} (hn : 0 < n) :
    (w n : ℝ) * Real.log n = ∑ d ∈ n.divisors, connected w d * (w (n / d) : ℝ) := by
  rw [← Nat.cons_self_properDivisors hn.ne', Finset.sum_cons, Nat.div_self hn,
    h₁, Nat.cast_one, mul_one, connected_eq w n]
  abel

/-- The bare ladder agrees with the normalized shear record throughout its band. -/
theorem bare_agrees_shear {K n : ℕ} (hn : 0 < n) (hK : n ≤ K) :
    connected bare n = ShearPrimeRecord.logSlope K n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    have eq_count {m : ℕ} (hm : 0 < m) (hmK : m ≤ K) :
        bare m = ShearSpectralZeta.normalizedShearMultiplicity K m := by
      simp [bare_pos hm, ShearSpectralZeta.normalizedShearMultiplicity_eq, hm.ne', hmK]
    rw [connected, ShearPrimeRecord.logSlope, eq_count hn hK]
    congr 1
    apply Finset.sum_congr rfl
    intro d _
    have hd := (Nat.mem_properDivisors.mp d.property).2
    rw [ih d.val hd (Nat.pos_of_mem_properDivisors d.property) (hd.le.trans hK),
      eq_count (Nat.one_lt_div_of_mem_properDivisors d.property).le ((Nat.div_le_self _ _).trans hK)]

theorem bare_weight {n : ℕ} (hn : 0 < n) :
    connected bare n = ArithmeticFunction.vonMangoldt n :=
  (bare_agrees_shear hn le_rfl).trans (ShearPrimeRecord.logSlope_eq_vonMangoldt n n hn le_rfl)

/-- Deduplicating the full spectrum recovers the prime-power weights at every positive label. -/
theorem support_weight {n : ℕ} (hn : 0 < n) :
    connected (support full) n = ArithmeticFunction.vonMangoldt n := by
  rw [support_full, bare_weight hn]

/-- A level outside the multiples of 16 and each of its divisors have bare counts. -/
theorem full_weight_of_not_dvd {n : ℕ} (hn : 0 < n) (h16 : ¬ 16 ∣ n) :
    connected full n = ArithmeticFunction.vonMangoldt n := by
  rw [← bare_weight hn]
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    have hw {d : ℕ} (hd : d ∣ n) (hdpos : 0 < d) : full d = bare d := by
      have h : ¬ 16 ∣ d := fun e => h16 (e.trans hd)
      have h' : ¬ 256 ∣ d := fun e => h ((by decide : 16 ∣ 256).trans e)
      simp [full_pos hdpos, bare_pos hdpos, h, h']
    rw [connected_eq full n, connected_eq bare n, hw (dvd_refl n) hn]
    apply congrArg (fun x : ℝ => (bare n : ℝ) * Real.log n - x)
    apply Finset.sum_congr rfl
    intro d hd
    obtain ⟨hdvd, hlt⟩ := Nat.mem_properDivisors.mp hd
    rw [ih d hlt (Nat.pos_of_mem_properDivisors hd) (fun e => h16 (e.trans hdvd)),
      hw (Nat.div_dvd_of_dvd hdvd) (Nat.one_lt_div_of_mem_properDivisors hd).le]

/-- Integer coefficients of log p on the ladder of powers of p. -/
def powerCoeff (w : ℕ → ℕ) (p k : ℕ) : ℤ :=
  (w (p^k) : ℤ) * k -
    ∑ j ∈ (Finset.range k).attach, powerCoeff w p j.val * (w (p^k / p^j.val) : ℤ)
termination_by k
decreasing_by exact Finset.mem_range.mp j.property

theorem connected_power (w : ℕ → ℕ) {p : ℕ} (hp : p.Prime) (k : ℕ) :
    connected w (p^k) = (powerCoeff w p k : ℝ) * Real.log p := by
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    rw [connected_eq, Nat.properDivisors_prime_pow hp, Finset.sum_map, Nat.cast_pow, Real.log_pow,
      powerCoeff]
    push_cast
    rw [← Finset.sum_attach (Finset.range k), sub_mul, Finset.sum_mul]
    congr 1
    · ring
    · apply Finset.sum_congr rfl
      intro j _
      simp only [Function.Embedding.coeFn_mk]
      rw [ih j.val (Finset.mem_range.mp j.property)]
      ring

theorem full_sixteen : connected full 16 = 41 * Real.log 2 := by
  have h := connected_power full Nat.prime_two 4
  have hc : powerCoeff full 2 4 = 41 := by decide +kernel
  simpa [hc] using h

theorem full_two_fifty_six : connected full 256 = -271 * Real.log 2 := by
  have h := connected_power full Nat.prime_two 8
  have hc : powerCoeff full 2 8 = -271 := by decide +kernel
  simpa [hc] using h

/-- At the very same two energies the support readout has weight log 2. -/
theorem support_at_witnesses :
    connected (support full) 16 = Real.log 2 ∧ connected (support full) 256 = Real.log 2 := by
  rw [support_weight (by decide), support_weight (by decide),
    show 16 = 2^4 by decide, show 256 = 2^8 by decide,
    ArithmeticFunction.vonMangoldt_apply_pow (by decide),
    ArithmeticFunction.vonMangoldt_apply_pow (by decide),
    ArithmeticFunction.vonMangoldt_apply_prime Nat.prime_two]
  exact ⟨rfl,rfl⟩

end Unification.TimeRecordWeights

#print axioms Unification.TimeRecordWeights.energy_label
#print axioms Unification.TimeRecordWeights.full_pos
#print axioms Unification.TimeRecordWeights.observed_weights
#print axioms Unification.TimeRecordWeights.convolution
#print axioms Unification.TimeRecordWeights.bare_weight
#print axioms Unification.TimeRecordWeights.support_weight
#print axioms Unification.TimeRecordWeights.connected_power
#print axioms Unification.TimeRecordWeights.full_sixteen
#print axioms Unification.TimeRecordWeights.full_two_fifty_six
#print axioms Unification.TimeRecordWeights.full_weight_of_not_dvd
#print axioms Unification.TimeRecordWeights.support_at_witnesses
