import DimensionalUnification.Core.Heat
import DimensionalUnification.Hangs.Alignment

/-!
# The threshold from the whole (premises 0, 13, 20, 22)

`Alignment.Registers q E t` reads a registration against a named `E`. Here `E` is taken from the
whole: its temperature from the whole's own long-time mean, and the bit from the core's second law.

**Three disjoint sets of modes of the whole** (distinct primes throughout): the record's `p`, the
few modes `q` that align (the supply, `N` of them), and the bath `b` (`M` of them, any `M ≥ 1`),
the whole's other modes. The 1 comes from the bath and the 2 from the aligned group.

**DERIVED.**
* `integral_collectiveOn`: the Haar mean of the bath's collective energy is exactly `1` for every
  `M ≥ 1`. Cross terms `e^{i(θ_j − θ_k)}`, `j ≠ k`, integrate to `0` (the torus is invariant under
  turning one mode half a turn, which flips the term's sign); this needs distinct primes.
* `bath_mean`, `bath_mean_from_fold`: the whole's time average of that energy along its history
  tends to `1`, uniformly in the starting state (`Whole.flow_uniform_haar`). So the bath's mean
  energy per collective degree of freedom, `kT b`, is `1` (`kT_eq_one`), for every bath. It is the
  whole's own average, not a parameter.
* `erase_bit`: clearing a bit costs at least `kT ln 2` (the core's second law, `S3`).
* Reading (a), `RegistersA`: collective `≥ kT ln 2`. Rejected: one mode alone registers at every
  label (`reject_a`), so registration would need no alignment, against premise 20.
* Reading (b), `RegistersB`: the excess over the bath's mean `≥ kT ln 2`, i.e.
  `E = kT (1 + ln 2) = 1 + ln 2` (`registersB_iff`). One mode never registers (`no_single_b`);
  registering needs `N ≥ 2` (`two_le_of_registersB`); for `N ≥ 2` the whole gives registering visits
  to every combination after every label, with the bath anywhere at once (`aligned_visit_bath`,
  `registered_sharedB`). `witness`: record `2`, supply `3, 5`, bath `7`: the threshold selects.
* The two is PrimePairs' two (`exact_registers_two`, `pair_registers`): a registration at an exact
  alignment away from the fold has `N = 2` exactly: `N ≥ 2` from (b), `N ≤ 2` from
  `PrimePairs.no_triple_aligns` (via `Alignment.collective_eq_iff`); and every distinct pair has
  such a label (`PrimePairs.pair_aligns`). This link is proved only for exact alignment; for
  near-alignment (`aligned_visit`) any `N ≥ 2` registers, and no upper bound is shown.

**NAMED** (inputs the whole does not supply here):
1. `kT`: that the bath's exact mean per collective degree of freedom is its `kT`. Only the mean
   is used. REMARK, not proved: for large `M` the bath's collective energy tends to an exponential
   law of mean `1` (Boltzmann at `kT = 1`, a central limit). The supply is not read as thermal: at
   `N = 2` its energy `1 + cos θ` has an arcsine law on `[0, 2]`.
2. `RegistersB`: that the energy the supply can transfer is its excess over the bath's mean (the
   bath's mean does no work).
3. The coupling `κ = 1/N` of the record to the supply (`Alignment.collective`).
**Trivial**: `collective_one`, `reject_a`, `no_single_b`, `two_le_of_registersB` (arithmetic
once `kT = 1`); `registered_sharedB` (Alignment with `E = 1 + ln 2`).
-/

namespace DimensionalUnification.Threshold

open Complex Function MeasureTheory Filter DimensionalUnification.Whole
  DimensionalUnification.Alignment
open scoped Topology

noncomputable section

/-! ## The bath's temperature: the whole's mean -/

theorem unit_add (a c : ModePhase) : unit (a + c) = unit a * unit c := by
  simp [unit, AddCircle.toCircle_add]

theorem unit_pi : unit ((Real.pi : ℝ) : ModePhase) = -1 := by
  simp [unit, AddCircle.toCircle_apply_mk, Circle.coe_exp, Complex.exp_pi_mul_I]

theorem unit_mul_conj (θ : ModePhase) : unit θ * starRingEnd ℂ (unit θ) = 1 := by
  rw [Complex.mul_conj']; simp [unit]

/-- The collective energy of modes `b`, read on a state of the whole. -/
def collectiveOn {M : ℕ} (b : Fin M → Nat.Primes) : C(State, ℂ) :=
  ⟨fun x => (collective (fun j => x (b j)) : ℂ), Complex.continuous_ofReal.comp
    ((continuous_intensity.div_const _).comp (continuous_pi fun _ => continuous_apply _))⟩

/-- The bath's temperature: the whole's mean of the collective energy of the bath modes `b`. -/
def kT {M : ℕ} (b : Fin M → Nat.Primes) : ℝ := (∫ x, collectiveOn b x ∂haar).re

theorem collective_eq_sum {M : ℕ} (θ : Fin M → ModePhase) :
    (collective θ : ℂ) = (M : ℂ)⁻¹ * ∑ i, ∑ j, unit (θ i) * starRingEnd ℂ (unit (θ j)) := by
  rw [collective, intensity]
  push_cast
  rw [← Complex.mul_conj', map_sum, Finset.sum_mul_sum, div_eq_inv_mul]

/-- **THEOREM** (cross terms vanish). For distinct modes the Haar mean of `e^{i(θ_i − θ_j)}` is `0`:
turning mode `b i` half a turn preserves Haar and flips the sign. -/
theorem integral_cross {M : ℕ} {b : Fin M → Nat.Primes} (hb : Injective b) {i j : Fin M}
    (hij : i ≠ j) : ∫ x, unit (x (b i)) * starRingEnd ℂ (unit (x (b j))) ∂haar = 0 := by
  classical
  have h := integral_add_left_eq_self (μ := haar)
    (fun x : State => unit (x (b i)) * starRingEnd ℂ (unit (x (b j))))
    (Function.update 0 (b i) ((Real.pi : ℝ) : ModePhase))
  have hne : b j ≠ b i := fun e => hij (hb e).symm
  simp only [Pi.add_apply, Function.update_self, Function.update_of_ne hne, Pi.zero_apply,
    zero_add, unit_add, unit_pi, neg_mul, one_mul, integral_neg] at h
  linear_combination -(1 / 2 : ℂ) * h

/-- **THEOREM** (the Haar mean is `1`). For `M ≥ 1` distinct modes, the mean collective energy
over the whole's states is exactly `1`. -/
theorem integral_collectiveOn {M : ℕ} [NeZero M] {b : Fin M → Nat.Primes} (hb : Injective b) :
    ∫ x, collectiveOn b x ∂haar = 1 := by
  have hint : ∀ i j, Integrable
      (fun x : State => unit (x (b i)) * starRingEnd ℂ (unit (x (b j)))) haar := fun i j =>
    (by unfold unit; fun_prop : Continuous _).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hij : ∀ i j, ∫ x, unit (x (b i)) * starRingEnd ℂ (unit (x (b j))) ∂haar =
      if i = j then 1 else 0 := fun i j => by
    split_ifs with h
    · subst h; simp [unit_mul_conj]
    · exact integral_cross hb h
  change ∫ x, (collective (fun j => x (b j)) : ℂ) ∂haar = 1
  simp_rw [collective_eq_sum]
  rw [integral_const_mul, integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ =>
    hint i j]
  simp_rw [integral_finsetSum _ fun j _ => hint _ j, hij]
  simp [NeZero.ne M]

theorem kT_eq_one {M : ℕ} [NeZero M] {b : Fin M → Nat.Primes} (hb : Injective b) : kT b = 1 := by
  simp [kT, integral_collectiveOn hb]

/-- **THEOREM** (the temperature is the whole's time average). Along the whole's history, from any
state, the time average of the bath's collective energy tends to `1`, uniformly. -/
theorem bath_mean {M : ℕ} [NeZero M] {b : Fin M → Nat.Primes} (hb : Injective b) :
    TendstoUniformly (fun T x => timeAvg (fun t => collectiveOn b (x + flow t)) T)
      (fun _ => (1 : ℂ)) atTop := by
  simpa [integral_collectiveOn hb] using flow_uniform_haar (collectiveOn b)

/-- **THEOREM**. From the fold, the time average of the bath's collective energy tends to `1`. -/
theorem bath_mean_from_fold {M : ℕ} [NeZero M] {b : Fin M → Nat.Primes} (hb : Injective b) :
    Tendsto (fun T => timeAvg (fun t => (collective (reading b t) : ℂ)) T) atTop (𝓝 1) := by
  change Tendsto (fun T => timeAvg (fun t => ((collective fun j => flow t (b j) : ℝ) : ℂ)) T)
    atTop (𝓝 1)
  simpa [collectiveOn] using (bath_mean hb).tendsto_at 0

/-! ## The bit: Landauer from the core -/

/-- One bit, uniform. -/
def fairBit : S0.ProbDist Bool where
  prob _ := 1 / 2
  nonneg _ := by norm_num
  sum_eq_one := by simp

/-- **THEOREM** (Landauer, from the core's second law). Clearing a bit costs at least `kT ln 2`. -/
theorem erase_bit {bath : S3.ThermalBath} (P : S3.ThermodynamicProcess Bool bath)
    (hi : P.initial = fairBit) (hf : P.final = S0.ProbDist.pointMass true) :
    bath.kT * Real.log 2 ≤ P.heat := by
  have h := P.second_law
  rw [hi, hf, S0.shannonEntropy_pointMass] at h
  have he : S0.shannonEntropy fairBit = Real.log 2 := by
    simp [S0.shannonEntropy, fairBit, Real.log_inv]
  simpa [he] using h

/-- The bath of `b` as the core's thermal bath, at the whole's `kT`. -/
def bath {M : ℕ} [NeZero M] {b : Fin M → Nat.Primes} (hb : Injective b) : S3.ThermalBath :=
  ⟨kT b, by rw [kT_eq_one hb]; norm_num⟩

/-! ## Two readings of "enough energy to erase a bit" -/

variable {M N : ℕ} (b : Fin M → Nat.Primes) (q : Fin N → Nat.Primes)

/-- Reading (a): the supply's collective energy pays for a bit at the bath's `kT`. -/
def RegistersA (t : ℝ) : Prop := kT b * Real.log 2 ≤ collective (reading q t)

/-- **NAMED** reading (b): the supply's excess over the bath's mean pays for a bit. -/
def RegistersB (t : ℝ) : Prop := kT b * Real.log 2 ≤ collective (reading q t) - kT b

theorem collective_one (θ : Fin 1 → ModePhase) : collective θ = 1 := by
  simp [collective, intensity, unit]

variable {b q}

/-- **THEOREM** (reject (a)). One mode alone registers under (a) at every label: no alignment. -/
theorem reject_a [NeZero M] (hb : Injective b) (q : Fin 1 → Nat.Primes) (t : ℝ) :
    RegistersA b q t := by
  rw [RegistersA, kT_eq_one hb, collective_one, one_mul]
  exact (Real.log_two_lt_d9.trans (by norm_num)).le

/-- **THEOREM** (the threshold). Under (b), `E = kT (1 + ln 2) = 1 + ln 2`. -/
theorem registersB_iff [NeZero M] (hb : Injective b) (t : ℝ) :
    RegistersB b q t ↔ Registers q (1 + Real.log 2) t := by
  rw [RegistersB, Registers, kT_eq_one hb]; constructor <;> intro h <;> linarith

theorem threshold_lt_two : 1 + Real.log 2 < 2 := by linarith [Real.log_two_lt_d9]

/-- **THEOREM**. Under (b) registering needs at least two modes. -/
theorem two_le_of_registersB [NeZero M] (hb : Injective b) {t : ℝ} (h : RegistersB b q t) :
    2 ≤ N := by
  rw [registersB_iff hb, Registers] at h
  have : (1 : ℝ) < N := by linarith [h.trans (collective_le _), Real.log_pos one_lt_two]
  exact_mod_cast this

/-- **THEOREM**. Under (b) one mode never registers. -/
theorem no_single_b [NeZero M] (hb : Injective b) (q : Fin 1 → Nat.Primes) (t : ℝ) :
    ¬ RegistersB b q t := fun h => by have := two_le_of_registersB hb h; omega

variable {d : ℕ} {L : Fin d → ℕ} [∀ X, NeZero (L X)] {p : Fin d → Nat.Primes}

/-- **THEOREM** (registering visits, with the bath anywhere). Record `p`, supply `q` (`N ≥ 2`),
bath `b`, all distinct primes. After every label, at one label, the record is in `c`, the supply
registers under (b), and the bath is in any open set `V` of its states. -/
theorem aligned_visit_bath [NeZero M] (hp : Injective p) (hq : Injective q) (hb : Injective b)
    (hpq : ∀ X j, p X ≠ q j) (hpb : ∀ X k, p X ≠ b k) (hqb : ∀ j k, q j ≠ b k) (hN : 2 ≤ N)
    {V : Set (Fin M → ModePhase)} (hV : IsOpen V) (hne : V.Nonempty) (c : Phase L) (a : ℝ) :
    ∃ t > a, Visits p c t ∧ RegistersB b q t ∧ reading b t ∈ V := by
  have hE : 1 + Real.log 2 < (N : ℝ) :=
    threshold_lt_two.trans_le (by exact_mod_cast hN)
  have hc : Continuous (collective (N := N)) := continuous_intensity.div_const _
  let U : Set (Fin (N + M) → ModePhase) :=
    {x | 1 + Real.log 2 < collective (fun j => x (Fin.castAdd M j)) ∧
      (fun k => x (Fin.natAdd N k)) ∈ V}
  have hU : IsOpen U :=
    (isOpen_lt continuous_const (hc.comp (by fun_prop))).inter (hV.preimage (by fun_prop))
  obtain ⟨v, hv⟩ := hne
  have hUne : U.Nonempty := by
    refine ⟨Fin.append 0 v, ?_, by simpa using hv⟩
    simp only [Fin.append_left]
    change _ < collective (0 : Fin N → ModePhase)
    rw [collective_zero]; exact hE
  obtain ⟨t, ht, hvis, hx⟩ := joint_visit hp (Fin.append_injective_iff.2 ⟨hq, hb, hqb⟩)
    (fun X j => by
      refine Fin.addCases (fun j => ?_) (fun k => ?_) j <;> simp [hpq, hpb]) hU hUne c a
  refine ⟨t, ht, hvis, (registersB_iff hb t).2 ?_, ?_⟩
  · have h := hx.1; simp only [reading, Fin.append_left] at h; exact h.le
  · have h := hx.2; simp only [reading, Fin.append_right] at h; exact h

/-- **THEOREM**. Under (b) with `N ≥ 2`, the registered set shares its separations. -/
theorem registered_sharedB {T : ℕ} [NeZero T] {p : Fin d → Nat.Primes} (hp : Injective p)
    (hq : Injective q) (hpq : ∀ X j, p X ≠ q j) (hN : 2 ≤ N) (a : ℝ) :
    S6b.SeparationsShared (registered p (fun _ => T) q (1 + Real.log 2) a) T :=
  registered_shared hp hq hpq (threshold_lt_two.trans_le (by exact_mod_cast hN)) a

/-! ## The two is PrimePairs' two, at exact alignment -/

/-- **THEOREM**. A registration under (b) at an exact alignment away from the fold has exactly two
modes: at least two from the threshold, at most two from `no_triple_aligns`. -/
theorem exact_registers_two [NeZero M] (hb : Injective b) (hq : Injective q) {t : ℝ} (ht : t ≠ 0)
    (hx : collective (reading q t) = N) (h : RegistersB b q t) : N = 2 := by
  have h2 := two_le_of_registersB hb h
  by_contra hne
  exact ht ((flow_eq_zero_iff t).1 ((collective_eq_iff (by omega) hq t).1 hx))

/-- **THEOREM**. Every two distinct modes align exactly at some label `t ≠ 0`, and register there. -/
theorem pair_registers [NeZero M] (hb : Injective b) {q : Fin 2 → Nat.Primes} (hq : Injective q) :
    ∃ t ≠ 0, collective (reading q t) = 2 ∧ RegistersB b q t := by
  have hne : ((q 0 : Nat.Primes) : ℕ) ≠ q 1 := fun e => by
    have := hq (Subtype.ext e); simp at this
  obtain ⟨t, ht, he⟩ := PrimePairs.pair_aligns (q 0).2 (q 1).2 hne
  have hx : collective (reading q t) = 2 := by
    have hs : ‖PrimePairs.signal (q 1) t‖ = 1 := by
      rw [PrimePairs.signal, ← Complex.ofReal_neg, Complex.norm_exp_ofReal_mul_I]
    simp only [collective, intensity, Fin.sum_univ_two, reading, unit_flow, he, ← two_mul,
      norm_mul, Complex.norm_conj, hs]
    norm_num
  refine ⟨t, ht, hx, (registersB_iff hb t).2 ?_⟩
  rw [Registers, hx]; exact threshold_lt_two.le

/-! ## Witness -/

private def P2 : Nat.Primes := ⟨2, Nat.prime_two⟩
private def P3 : Nat.Primes := ⟨3, Nat.prime_three⟩
private def P5 : Nat.Primes := ⟨5, by norm_num⟩
private def P7 : Nat.Primes := ⟨7, by norm_num⟩

/-- **THEOREM** (witness). Record `2`, two windows; supply `3, 5`; bath `7`, at `kT = 1`. After
every label, every combination is visited at a label that registers under (b) and at one that does
not. -/
theorem witness (c : Phase (fun _ : Fin 1 => 2)) (a : ℝ) :
    kT ![P7] = 1 ∧ (∃ t > a, Visits ![P2] c t ∧ RegistersB ![P7] ![P3, P5] t) ∧
      ∃ t > a, Visits ![P2] c t ∧ ¬ RegistersB ![P7] ![P3, P5] t := by
  have hp : Injective ![P2] := fun i j _ => Subsingleton.elim i j
  have hb : Injective ![P7] := fun i j _ => Subsingleton.elim i j
  have hq : Injective ![P3, P5] := by
    intro i j h; fin_cases i <;> fin_cases j <;>
      first | rfl | (have := congrArg Subtype.val h; simp [P3, P5] at this)
  have hpq : ∀ X j, ![P2] X ≠ ![P3, P5] j := by
    intro X j h; fin_cases X; fin_cases j <;>
      (have := congrArg Subtype.val h; simp [P2, P3, P5] at this)
  refine ⟨kT_eq_one hb, ?_, ?_⟩
  · obtain ⟨t, ht, hv, he⟩ := aligned_visit hp hq hpq
      (threshold_lt_two.trans_le (by norm_num)) c a
    exact ⟨t, ht, hv, (registersB_iff hb t).2 he.le⟩
  · have hc : Continuous (collective (N := 2)) := continuous_intensity.div_const _
    have h0 : collective ![(0 : ModePhase), ((Real.pi : ℝ) : ModePhase)] = 0 := by
      simp [collective, intensity, unit, AddCircle.toCircle_apply_mk, Circle.coe_exp,
        Complex.exp_pi_mul_I]
    obtain ⟨t, ht, hv, he⟩ := joint_visit hp hq hpq (isOpen_lt hc continuous_const)
      ⟨_, show collective ![(0 : ModePhase), ((Real.pi : ℝ) : ModePhase)] < 1 by
        rw [h0]; norm_num⟩ c a
    refine ⟨t, ht, hv, fun h => ?_⟩
    rw [registersB_iff hb, Registers] at h
    have he' : collective (reading ![P3, P5] t) < 1 := he
    linarith [Real.log_pos one_lt_two]

end

end DimensionalUnification.Threshold

#print axioms DimensionalUnification.Threshold.integral_collectiveOn
#print axioms DimensionalUnification.Threshold.bath_mean
#print axioms DimensionalUnification.Threshold.bath_mean_from_fold
#print axioms DimensionalUnification.Threshold.erase_bit
#print axioms DimensionalUnification.Threshold.reject_a
#print axioms DimensionalUnification.Threshold.registersB_iff
#print axioms DimensionalUnification.Threshold.two_le_of_registersB
#print axioms DimensionalUnification.Threshold.no_single_b
#print axioms DimensionalUnification.Threshold.aligned_visit_bath
#print axioms DimensionalUnification.Threshold.registered_sharedB
#print axioms DimensionalUnification.Threshold.exact_registers_two
#print axioms DimensionalUnification.Threshold.pair_registers
#print axioms DimensionalUnification.Threshold.witness
