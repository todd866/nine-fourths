import DimensionalUnification.Hangs.BeatTicks

/-!
# Alignment: when a visit by the whole registers (premise 20)

"Waves in an infinite-dimensional space have to line up at some point if they are to create any kind
of structure. When they do line up, there can be sufficient energy for energy transfer to happen in
the spacetime record: enough to erase a bit." (Premise 20.)

**The object of the whole.** Besides the `d` modes a record reads (`p`), the whole has every other
prime mode. Take any `N` of them, `q` (distinct, none read by the record). Their phases at label `t`
are `Whole.reading q t`. Each is a unit mode `e^{iθ}`. Their sum `Σ e^{iθ_j}` is their collective
mode. Two measures of it:
* `intensity`: `|Σ e^{iθ_j}|²`, what the modes pass together to one receiver. At most `N²`.
* `collective`: `|Σ e^{iθ_j}|² / N`, the energy in the normalised mode `(1/√N) Σ e^{iθ_j}`. At most
  `N`, the energy the `N` unit modes hold in total (`collective_le`).
`E` is read against `collective`: the energy is conserved (premise 4) and `N` unit modes hold `N`,
so no more than `N` can enter the record from them. This is nine-fourths' `CoherentSupply`
(`RegistrationHeat/AlignmentThreshold.lean`: payable when `k_B T ln 2 ≤ κ |Z|²`) with coupling
`κ = 1/N`. Read against `intensity` instead, every statement holds with `N E` for `E`.

**What needs the whole** (`aligned_visit`, from `Whole.dense_reading` on the union of the record's
modes and the supply's). After every label, at one label `t`, the record is in any window
combination `c` and the supply's modes are within any tolerance of the fold's phase, so their
collective mode carries more than any `E < N`. This holds for EVERY supply `q` of `N` distinct modes
outside the record. So, with the named threshold `Registers` (a visit registers when the
collective mode carries at least `E`), every combination is registered after every label once
`E < N` (`visitRegisters`, `registered_shared`): `BeatTicks.VisitRegisters` is reduced to `E < N`.

**What does not.** `never_registers`: if `N < E`, no label registers. That is only the triangle
inequality (`collective_le`); the whole is not used. `edge_registers_iff`: if `E = N`, for `N ≥ 3`,
a label registers iff it is the fold `t = 0` (`collective_eq_iff`, `Whole.flow_eq_zero_iff`; the
triple step is `PrimePairs.no_triple_aligns`, from unique factorisation). That uses the modes'
frequencies, not the whole's density. For `N = 2` the edge is met at every beat
of the pair, so `3 ≤ N` is needed there. `witness`: the threshold selects. For `q = 3, 5` and
`E = 1`, after every label some visits to each combination register and some do not.

**NAMED.** `Registers` (premise 20: `E` is "enough to erase a bit"; no value is assumed; `k_B T ln 2`
is one reading of `E`, in the record's units; `Hangs/Threshold.lean` takes `E = kT(1 + ln 2)` from the whole). Which modes supply the alignment is NOT named: the
theorems hold for every choice of `N` distinct modes outside the record. Not derived: why the
record couples to the collective mode with `κ = 1/N`, and how large `E` is.
**Trivial**: `collective_le` (triangle inequality), `never_registers` (from it), `visitRegisters`
and `registered_shared` once `aligned_visit` is in hand.
-/

namespace DimensionalUnification.Alignment

open Complex Function Set DimensionalUnification.Whole DimensionalUnification.PrimePairs

noncomputable section

/-- The unit mode of a phase, `e^{iθ}`. -/
def unit (θ : ModePhase) : ℂ := (θ.toCircle : ℂ)

/-- The intensity of `N` modes' sum, `|Σ e^{iθ_j}|²`. -/
def intensity {N : ℕ} (θ : Fin N → ModePhase) : ℝ := ‖∑ j, unit (θ j)‖ ^ 2

/-- The energy of the normalised collective mode `(1/√N) Σ e^{iθ_j}`. -/
def collective {N : ℕ} (θ : Fin N → ModePhase) : ℝ := intensity θ / N

theorem continuous_intensity {N : ℕ} : Continuous (intensity (N := N)) := by
  unfold intensity unit
  fun_prop

theorem intensity_le {N : ℕ} (θ : Fin N → ModePhase) : intensity θ ≤ (N : ℝ) ^ 2 := by
  have h : ‖∑ j, unit (θ j)‖ ≤ N :=
    (norm_sum_le _ _).trans (by simp [unit])
  exact pow_le_pow_left₀ (norm_nonneg _) h 2

theorem intensity_zero (N : ℕ) : intensity (0 : Fin N → ModePhase) = (N : ℝ) ^ 2 := by
  simp [intensity, unit]

/-- **THEOREM** (the collective mode holds at most what the modes hold). -/
theorem collective_le {N : ℕ} (θ : Fin N → ModePhase) : collective θ ≤ N := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp [collective]
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  rw [collective, div_le_iff₀ hN', ← sq]
  exact intensity_le θ

theorem collective_zero (N : ℕ) : collective (0 : Fin N → ModePhase) = N := by
  rw [collective, intensity_zero, sq, mul_self_div_self]

/-! ## What needs the whole -/

variable {d N : ℕ} {L : Fin d → ℕ} [∀ X, NeZero (L X)] {p : Fin d → Nat.Primes}

/-- **THEOREM** (joint visit). For any `N` distinct modes `q` outside the record's modes `p`, any
open nonempty set `U` of their phases and any combination `c`: after every label, at one label,
the record is in `c` and the `q` are in `U`. From the whole's density (`dense_reading`). -/
theorem joint_visit (hp : Injective p) {q : Fin N → Nat.Primes} (hq : Injective q)
    (hpq : ∀ X j, p X ≠ q j) {U : Set (Fin N → ModePhase)} (hU : IsOpen U) (hne : U.Nonempty)
    (c : Phase L) (a : ℝ) : ∃ t > a, Visits p c t ∧ reading q t ∈ U := by
  let A : Set (Fin (d + N) → ModePhase) :=
    {x | (fun X => x (Fin.castAdd N X)) ∈ window L c ∧ (fun j => x (Fin.natAdd d j)) ∈ U}
  have hA : IsOpen A :=
    ((isOpen_set_pi finite_univ fun _ _ => isOpen_arc _ _).preimage (by fun_prop)).inter
      (hU.preimage (by fun_prop))
  obtain ⟨w, hw⟩ : (window L c).Nonempty := univ_pi_nonempty_iff.2 fun X => arc_nonempty (c X)
  obtain ⟨u, hu⟩ := hne
  have hAne : A.Nonempty := ⟨Fin.append w u, by simpa [A] using hw, by simpa [A] using hu⟩
  obtain ⟨_, ⟨t, ht, rfl⟩, hx⟩ :=
    (dense_reading (Fin.append_injective_iff.2 ⟨hp, hq, hpq⟩) (a + 1)).exists_mem_open hA hAne
  refine ⟨t, by simp only [mem_Ici] at ht; linarith, ?_, ?_⟩
  · have h := hx.1; simp only [reading, Fin.append_left] at h; exact h
  · have h := hx.2; simp only [reading, Fin.append_right] at h; exact h

/-- **THEOREM** (aligned visit). For EVERY `N` distinct modes outside the record and every
`E < N`: after every label, at one label, the record is in `c` and the collective mode of the `N`
carries more than `E`. -/
theorem aligned_visit (hp : Injective p) {q : Fin N → Nat.Primes} (hq : Injective q)
    (hpq : ∀ X j, p X ≠ q j) {E : ℝ} (hE : E < N) (c : Phase L) (a : ℝ) :
    ∃ t > a, Visits p c t ∧ E < collective (reading q t) := by
  have hc : Continuous (collective (N := N)) := continuous_intensity.div_const _
  exact joint_visit hp hq hpq (isOpen_lt continuous_const hc)
    ⟨0, by simpa [collective_zero] using hE⟩ c a

/-- **NAMED THRESHOLD** (premise 20). At label `t` the modes `q` supply a registration when their
collective mode carries at least `E`, "enough to erase a bit". No value of `E` is assumed;
`k_B T ln 2` is one reading of it. -/
def Registers (q : Fin N → Nat.Primes) (E t : ℝ) : Prop := E ≤ collective (reading q t)

/-- The combinations the whole visits after `a` at labels where `q` supply a registration. -/
def registered (p : Fin d → Nat.Primes) (L : Fin d → ℕ) (q : Fin N → Nat.Primes) (E a : ℝ) :
    Set (Phase L) :=
  {c | ∃ t > a, Visits p c t ∧ Registers q E t}

/-- **THEOREM** (`VisitRegisters` from the whole, under the named threshold). For every supply of
`N` distinct modes outside the record and `E < N`, every visited combination is registered, at some
label. Not at every visit: `witness`. -/
theorem visitRegisters (hp : Injective p) {q : Fin N → Nat.Primes} (hq : Injective q)
    (hpq : ∀ X j, p X ≠ q j) {E : ℝ} (hE : E < N) (a : ℝ) :
    BeatTicks.VisitRegisters p (registered p L q E a) a := fun c _ => by
  obtain ⟨t, ht, hv, he⟩ := aligned_visit hp hq hpq hE c a
  exact ⟨t, ht, hv, he.le⟩

/-- **THEOREM**. So the registered set shares its separations. -/
theorem registered_shared {T : ℕ} [NeZero T] (hp : Injective p) {q : Fin N → Nat.Primes}
    (hq : Injective q) (hpq : ∀ X j, p X ≠ q j) {E : ℝ} (hE : E < N) (a : ℝ) :
    S6b.SeparationsShared (registered p (fun _ => T) q E a) T :=
  BeatTicks.shared_of_visitRegisters hp (visitRegisters hp hq hpq hE a)

/-! ## Above the ceiling: the triangle inequality, no whole -/

omit [∀ X, NeZero (L X)] in
/-- **THEOREM** (trivial: triangle inequality). If `N < E`, no label registers. -/
theorem never_registers (q : Fin N → Nat.Primes) {E : ℝ} (hE : (N : ℝ) < E) (t : ℝ) :
    ¬ Registers q E t := fun h => (h.trans (collective_le _)).not_gt hE

/-! ## The edge: exact alignment, from the independence of the `log p` (no density) -/

theorem unit_flow (t : ℝ) (q : Nat.Primes) : unit (flow t q) = starRingEnd ℂ (signal q t) := by
  simp only [unit, flow, AddCircle.toCircle_apply_mk, Circle.coe_exp, signal, ← Complex.exp_conj]
  congr 1
  rw [map_mul, map_neg, Complex.conj_ofReal, Complex.conj_I]
  field_simp

/-- **THEOREM** (exact alignment only at the fold). For `N ≥ 3` distinct modes, the collective
mode carries all `N` at label `t` iff the whole is at its fold. -/
theorem collective_eq_iff {N : ℕ} (hN : 3 ≤ N) {q : Fin N → Nat.Primes} (hq : Injective q)
    (t : ℝ) : collective (reading q t) = N ↔ flow t = 0 := by
  rw [flow_eq_zero_iff]
  refine ⟨fun h => by_contra fun ht => ?_, fun h => ?_⟩
  · have hN' : (N : ℝ) ≠ 0 := by positivity
    have hi : intensity (reading q t) = (N : ℝ) ^ 2 := by
      rw [collective, div_eq_iff hN'] at h; rw [h]; ring
    have hn : ‖∑ j, unit (reading q t j)‖ = ∑ j : Fin N, ‖unit (reading q t j)‖ := by
      have : ‖∑ j, unit (reading q t j)‖ = N :=
        (pow_left_inj₀ (norm_nonneg _) (Nat.cast_nonneg _) two_ne_zero).1 hi
      simpa [unit] using this
    have ray := (norm_sum_eq_iff_pairwise_sameRay (s := Finset.univ)).1 hn
    have eq : ∀ i j : Fin N, signal (q i) t = signal (q j) t := fun i j => by
      by_cases hij : i = j
      · rw [hij]
      have := (sameRay_iff_of_norm_eq (by simp [unit])).1
        (ray (Finset.mem_coe.2 (Finset.mem_univ i)) (Finset.mem_coe.2 (Finset.mem_univ j)) hij)
      simpa [reading, unit_flow] using congrArg (starRingEnd ℂ) this
    let i0 : Fin N := ⟨0, by omega⟩; let i1 : Fin N := ⟨1, by omega⟩; let i2 : Fin N := ⟨2, by omega⟩
    have ne : ∀ {a b : Fin N}, a ≠ b → ((q a : ℕ)) ≠ q b := fun h e =>
      h (hq (Subtype.ext e))
    exact no_triple_aligns (q i0).2 (q i1).2 (q i2).2 (ne (by simp [i0, i1, Fin.ext_iff]))
      (ne (by simp [i0, i2, Fin.ext_iff])) (ne (by simp [i1, i2, Fin.ext_iff])) ht
      ⟨eq i0 i1, eq i0 i2⟩
  · have : reading q t = 0 := by funext j; simp [reading, h, flow_zero]
    rw [this, collective_zero]

/-- **THEOREM** (the edge). If `E = N` and `N ≥ 3`, a label registers iff it is the fold. -/
theorem edge_registers_iff (hN : 3 ≤ N) {q : Fin N → Nat.Primes} (hq : Injective q) (t : ℝ) :
    Registers q N t ↔ t = 0 := by
  rw [Registers, ← flow_eq_zero_iff, ← collective_eq_iff hN hq]
  exact ⟨fun h => le_antisymm (collective_le _) h, fun h => h.ge⟩

/-! ## Witness: the threshold selects -/

private def P2 : Nat.Primes := ⟨2, Nat.prime_two⟩
private def P3 : Nat.Primes := ⟨3, Nat.prime_three⟩
private def P5 : Nat.Primes := ⟨5, by norm_num⟩

/-- **THEOREM** (witness). Record mode `2`, two windows; supply `3, 5`; `E = 1 < 2`. After every
label, every combination is visited both at a registering label and at one that does not register. -/
theorem witness (c : Phase (fun _ : Fin 1 => 2)) (a : ℝ) :
    (∃ t > a, Visits ![P2] c t ∧ Registers ![P3, P5] 1 t) ∧
      ∃ t > a, Visits ![P2] c t ∧ ¬ Registers ![P3, P5] 1 t := by
  have hp : Injective ![P2] := fun i j _ => Subsingleton.elim i j
  have hq : Injective ![P3, P5] := by
    intro i j h; fin_cases i <;> fin_cases j <;>
      first | rfl | (have := congrArg Subtype.val h; simp [P3, P5] at this)
  have hpq : ∀ X j, ![P2] X ≠ ![P3, P5] j := by
    intro X j h; fin_cases X; fin_cases j <;> (have := congrArg Subtype.val h; simp [P2, P3, P5] at this)
  refine ⟨?_, ?_⟩
  · obtain ⟨t, ht, hv, he⟩ := aligned_visit hp hq hpq (E := 1) (by norm_num) c a
    exact ⟨t, ht, hv, he.le⟩
  · have hc : Continuous (collective (N := 2)) := continuous_intensity.div_const _
    have h0 : collective ![(0 : ModePhase), ((Real.pi : ℝ) : ModePhase)] = 0 := by
      simp [collective, intensity, unit, AddCircle.toCircle_apply_mk, Circle.coe_exp,
        Complex.exp_pi_mul_I]
    obtain ⟨t, ht, hv, he⟩ := joint_visit hp hq hpq (isOpen_lt hc continuous_const)
      ⟨_, show collective ![(0 : ModePhase), ((Real.pi : ℝ) : ModePhase)] < 1 by
        rw [h0]; norm_num⟩ c a
    exact ⟨t, ht, hv, fun h => (lt_of_le_of_lt h he).false⟩

end

end DimensionalUnification.Alignment

#print axioms DimensionalUnification.Alignment.collective_le
#print axioms DimensionalUnification.Alignment.collective_eq_iff
#print axioms DimensionalUnification.Alignment.joint_visit
#print axioms DimensionalUnification.Alignment.aligned_visit
#print axioms DimensionalUnification.Alignment.visitRegisters
#print axioms DimensionalUnification.Alignment.registered_shared
#print axioms DimensionalUnification.Alignment.never_registers
#print axioms DimensionalUnification.Alignment.edge_registers_iff
#print axioms DimensionalUnification.Alignment.witness
