import Unification.PrimeCollapse
import Unification.RegistrationHeat.Capacity

/-!
# The heat of dephasing, from the prime oscillators up

The whole is the prime torus `PrimeTorus = Nat.Primes → Phase` with its reversible flow. A cut keeps
a finite set `s` of prime phases; collapse onto it is the Haar average over the discarded phases
(`PrimeDuality.collapse`), which keeps a character exactly when it is supported on `s`
(`PrimeDuality.collapse_primeChar`). This module builds the heat of a registration from that and
from the second law, with no Hilbert-space premise.

**Modes and labels.** A system with finitely many modes `ι` is coupled to the whole by giving each
mode a character `κ i` (an exponent vector). A pair of modes `(i, j)` carries an amplitude `c i j`;
seen through the phases of the whole it reads `c i j · χ_{κ i − κ j}`. The **label** of a mode is
the part of its character on the discarded phases, `modeLabel s κ i = dropPart s (κ i)`.

* `collapse_coupledModes` (THEOREM): collapsing onto `s` keeps the amplitude of every pair of
  modes with the same label and kills every pair with different labels. The collapse is the
  pinching onto label blocks (`MeasurementAsErasure.pinch`), followed by the retained phases. The
  blocks are not chosen: they are the fibres of `modeLabel`, fixed by which primes the cut keeps.
  `PrimeDuality.collapse_dephases` is the case of one qubit.
* `labelDist`, `labelInfo`: with mode weights `w`, the label is a random variable on the blocks.
  This is the information the collapse adds to the record. `labelInfo_le_log_card`: it is at most
  the logarithm of the number of labels.
* `collapse_adds_at_most_label` (THEOREM): for any joint distribution of a configuration and its
  label, the collapse adds at most the label's information, `H(config, label) − H(config) ≤
  H(label)`.

**The `n × n × n` whole** (`TripleCoupling`). Three disjoint families of `n` primes, all discarded
by the cut; the mode `(i, j, k)` is coupled through `p_i q_j r_k`. `TripleCoupling.nonempty`: such a
coupling exists for every `n` and every finite cut (there are infinitely many primes).
`TripleCoupling.label_injective`: the `n³` modes have `n³` distinct labels (unique factorisation),
so the collapse separates every triple (`TripleCoupling.collapse_kills_cross`). With equal weights
the label carries `3 ln n` (`TripleCoupling.labelInfo_uniform`).

**Into a record of `n ^ w` cells** (`TripleCoupling.forced_merge`). Absorbing that label into a
record with at most `n ^ w` states costs every second-law process at least `k_B T (3 − w) ln n`;
no readout of the triples into `n ^ w` cells is injective when `w < 3`; the readout cut ticks by
at least `(3 − w) log₂ n`. At `w = 9/4`: cubic information in, `n^{9/4}` registered, `(3/4) ln n`
merged and paid for at each collapse.

The hypothesis that ties a collapse's blocks to the `n × n × n` product is `TripleCoupling`: the
system's modes are index triples coupled through products of three prime families outside the
cut. It is a structure, and it is inhabited for every `n` and `s`; what is assumed of a given
system is that it is coupled this way.
-/

namespace Unification.RegistrationCore

open PrimeDuality TimeInfiniteD MeasurementAsErasure Matrix Landauer Finset

noncomputable section

/-! ## Modes, labels and the collapse -/

section Modes

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The label of mode `i` under the cut `s`: the part of its character on the discarded phases. -/
def modeLabel (s : Finset Nat.Primes) (κ : ι → Nat.Primes →₀ ℤ) (i : ι) : Nat.Primes →₀ ℤ :=
  dropPart s (κ i)

/-- The labels as a finite set of blocks. -/
def labelBlock (s : Finset Nat.Primes) (κ : ι → Nat.Primes →₀ ℤ) :
    ι → Set.range (modeLabel s κ) :=
  Set.rangeFactorization (modeLabel s κ)

omit [Fintype ι] [DecidableEq ι] in
theorem labelBlock_eq_iff (s : Finset Nat.Primes) (κ : ι → Nat.Primes →₀ ℤ) (i j : ι) :
    labelBlock s κ i = labelBlock s κ j ↔ modeLabel s κ i = modeLabel s κ j :=
  Subtype.ext_iff

/-- The phase the whole gives mode `i`. -/
def modePhase (κ : ι → Nat.Primes →₀ ℤ) (x : PrimeTorus) (i : ι) : ℂ := primeChar (κ i) x

/-- Pair amplitudes `c` seen through the phases of the whole at `x`. -/
def coupledModes (κ : ι → Nat.Primes →₀ ℤ) (x : PrimeTorus) (c : Matrix ι ι ℂ) : Matrix ι ι ℂ :=
  diagonal (modePhase κ x) * c * star (diagonal (modePhase κ x))

theorem coupledModes_apply (κ : ι → Nat.Primes →₀ ℤ) (x : PrimeTorus) (c : Matrix ι ι ℂ)
    (i j : ι) : coupledModes κ x c i j = c i j * primeChar (κ i - κ j) x := by
  simp only [coupledModes, star_eq_conjTranspose, diagonal_conjTranspose, mul_diagonal,
    diagonal_mul, Pi.star_apply, RCLike.star_def, modePhase]
  rw [mul_comm (primeChar _ x : ℂ), mul_assoc, primeChar_mul_conj]

theorem dropPart_sub (s : Finset Nat.Primes) (k l : Nat.Primes →₀ ℤ) :
    dropPart s (k - l) = dropPart s k - dropPart s l :=
  Finsupp.filter_sub _ _ _

omit [Fintype ι] [DecidableEq ι] in
/-- Two modes interfere through a character supported on the cut exactly when they have the same
label. -/
theorem support_sub_subset_iff (s : Finset Nat.Primes) (κ : ι → Nat.Primes →₀ ℤ) (i j : ι) :
    (((κ i - κ j).support : Finset Nat.Primes) : Set Nat.Primes) ⊆ s ↔
      modeLabel s κ i = modeLabel s κ j := by
  rw [← dropPart_eq_zero_iff, dropPart_sub, sub_eq_zero]
  rfl

/-- **THEOREM** (collapse is pinching onto labels). Collapsing the coupled pair amplitudes onto
the cut `s` gives the coupled pinched amplitudes: pairs with the same label are kept, pairs with
different labels are killed. -/
theorem collapse_coupledModes (s : Finset Nat.Primes) (κ : ι → Nat.Primes →₀ ℤ)
    (c : Matrix ι ι ℂ) (x : PrimeTorus) :
    Matrix.of (fun i j => collapse s (fun y => coupledModes κ y c i j) x) =
      coupledModes κ x (pinch (labelBlock s κ) c) := by
  ext i j
  simp only [Matrix.of_apply, coupledModes_apply]
  rw [collapse_const_mul, collapse_primeChar, pinch_apply]
  by_cases h : modeLabel s κ i = modeLabel s κ j
  · have hb : labelBlock s κ i = labelBlock s κ j := (labelBlock_eq_iff s κ i j).2 h
    simp [hb, (support_sub_subset_iff s κ i j).2 h]
  · have hb : labelBlock s κ i ≠ labelBlock s κ j := fun e => h ((labelBlock_eq_iff s κ i j).1 e)
    have hs : ¬ (((κ i - κ j).support : Finset Nat.Primes) : Set Nat.Primes) ⊆ s :=
      fun e => h ((support_sub_subset_iff s κ i j).1 e)
    simp [hb, hs]

/-- **THEOREM**. The collapse kills the amplitude of every pair of modes with different labels and
keeps every pair with the same label as it was. -/
theorem collapse_coupledModes_apply (s : Finset Nat.Primes) (κ : ι → Nat.Primes →₀ ℤ)
    (c : Matrix ι ι ℂ) (x : PrimeTorus) (i j : ι) :
    collapse s (fun y => coupledModes κ y c i j) x =
      if modeLabel s κ i = modeLabel s κ j then coupledModes κ x c i j else 0 := by
  have h := congrFun (congrFun (collapse_coupledModes s κ c x) i) j
  simp only [Matrix.of_apply] at h
  rw [h, coupledModes_apply, coupledModes_apply, pinch_apply]
  by_cases hl : modeLabel s κ i = modeLabel s κ j
  · simp [hl, (labelBlock_eq_iff s κ i j).2 hl]
  · have hb : labelBlock s κ i ≠ labelBlock s κ j := fun e => hl ((labelBlock_eq_iff s κ i j).1 e)
    simp [hl, hb]

/-- The distribution of the label when the modes have weights `w`. -/
def labelDist (s : Finset Nat.Primes) (κ : ι → Nat.Primes →₀ ℤ) (w : ProbDist ι) :
    ProbDist (Set.range (modeLabel s κ)) :=
  pushDist (labelBlock s κ) w

/-- The information the collapse adds to the record: the label's entropy, in nats. -/
def labelInfo (s : Finset Nat.Primes) (κ : ι → Nat.Primes →₀ ℤ) (w : ProbDist ι) : ℝ :=
  shannonEntropy (labelDist s κ w)

omit [DecidableEq ι] in
/-- **THEOREM**. The label information is at most the logarithm of the number of labels, and at
most that of the number of modes. -/
theorem labelInfo_le_log_card (s : Finset Nat.Primes) (κ : ι → Nat.Primes →₀ ℤ)
    (w : ProbDist ι) :
    labelInfo s κ w ≤ Real.log (Fintype.card (Set.range (modeLabel s κ)) : ℝ) ∧
      labelInfo s κ w ≤ Real.log (Fintype.card ι : ℝ) := by
  refine ⟨shannonEntropy_le_log_card _, ?_⟩
  refine (shannonEntropy_le_log_card _).trans ?_
  have hpos : (0 : ℝ) < Fintype.card (Set.range (modeLabel s κ)) := by
    have := (labelDist s κ w).card_pos; exact_mod_cast this
  exact Real.log_le_log hpos (by exact_mod_cast Fintype.card_range_le (modeLabel s κ))

/-- **THEOREM** (a collapse adds at most its label). For any joint distribution of a configuration
`a` and a label `b`, `H(a, b) − H(a) ≤ H(b)`. -/
theorem collapse_adds_at_most_label {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α]
    [DecidableEq β] (J : ProbDist (α × β)) :
    shannonEntropy J - shannonEntropy (fstDist J) ≤ shannonEntropy (sndDist J) := by
  have := shannonEntropy_le_add_marginals J
  linarith

end Modes

/-! ## The `n × n × n` whole -/

open NineFourthsTime MergingRecord

/-- **The coupling of the bilinear whole.** Three disjoint families of `n` primes (`prime (0, i)`,
`prime (1, j)`, `prime (2, k)`), none of them kept by the cut `s`. -/
structure TripleCoupling (n : ℕ) (s : Finset Nat.Primes) where
  /-- The primes of the three families. -/
  prime : Fin 3 × Fin n → Nat.Primes
  inj : Function.Injective prime
  /-- The cut discards every one of them. -/
  off : ∀ a, prime a ∉ s

namespace TripleCoupling

variable {n : ℕ} {s : Finset Nat.Primes} (T : TripleCoupling n s)

/-- The character of the mode `(i, j, k)`: the product `p_i q_j r_k`. -/
def mode (x : Triple n) : Nat.Primes →₀ ℤ :=
  Finsupp.single (T.prime (0, x.1)) 1 + Finsupp.single (T.prime (1, x.2.1)) 1 +
    Finsupp.single (T.prime (2, x.2.2)) 1

theorem mode_apply (x : Triple n) (a : Fin 3 × Fin n) :
    T.mode x (T.prime a) =
      (if (0, x.1) = a then 1 else 0) + (if (1, x.2.1) = a then 1 else 0) +
        (if (2, x.2.2) = a then 1 else 0) := by
  simp [mode, Finsupp.single_apply, T.inj.eq_iff]

theorem mode_injective : Function.Injective T.mode := by
  rintro ⟨i, j, k⟩ ⟨i', j', k'⟩ h
  have h0 := congrArg (fun f => f (T.prime (0, i))) h
  have h1 := congrArg (fun f => f (T.prime (1, j))) h
  have h2 := congrArg (fun f => f (T.prime (2, k))) h
  simp only [mode_apply, Prod.mk.injEq] at h0 h1 h2
  simp at h0 h1 h2
  rw [h0, h1, h2]

/-- The cut discards every phase the triple modes use, so each label is the whole character. -/
theorem modeLabel_eq (x : Triple n) : modeLabel s T.mode x = T.mode x := by
  simp [modeLabel, dropPart, mode, Finsupp.filter_add, Finsupp.filter_single_of_pos, T.off]

/-- **THEOREM** (the collapse separates all `n³` triples). -/
theorem label_injective : Function.Injective (modeLabel s T.mode) := by
  intro x y h
  rw [T.modeLabel_eq, T.modeLabel_eq] at h
  exact T.mode_injective h

theorem labelBlock_injective : Function.Injective (labelBlock s T.mode) := fun x y h =>
  T.label_injective ((labelBlock_eq_iff s T.mode x y).1 h)

/-- **THEOREM**. Collapsing onto the cut kills the amplitude between every two distinct triples. -/
theorem collapse_kills_cross (c : Matrix (Triple n) (Triple n) ℂ) (x : PrimeTorus) {a b : Triple n}
    (hab : a ≠ b) : collapse s (fun y => coupledModes T.mode y c a b) x = 0 := by
  rw [collapse_coupledModes_apply]
  split_ifs with h
  · exact absurd (T.label_injective h) hab
  · rfl

/-- **THEOREM** (cubic information in). With equal weights on the `n³` modes, the label the
collapse adds carries `3 ln n`. -/
theorem labelInfo_uniform [NeZero n] :
    labelInfo s T.mode (ProbDist.uniformOn Finset.univ Finset.univ_nonempty) =
      3 * Real.log (n : ℝ) := by
  unfold labelInfo labelDist
  rw [shannonEntropy_push_uniformOn_of_injOn _ _ _ (T.labelBlock_injective.injOn),
    Finset.card_univ, card_triple, Nat.cast_pow, Real.log_pow]
  push_cast; ring

/-- **THEOREM** (the merge forced by a record of `n ^ w` cells). Let the `n³` modes be coupled to
the whole through `T` with equal weights, and let the label the collapse adds enter a record with
at most `n ^ w` states.

1. The collapse kills every amplitude between distinct triples.
2. The label carries `3 ln n`.
3. Every second-law process that absorbs the label into the record exports at least
   `k_B T (3 − w) ln n`, whatever the record held before.
4. For `n ≥ 2` and `w < 3`, no readout of the triples into at most `n ^ w` cells is injective.
5. Every process that carries out the readout cut's readout step exports at least
   `k_B T ln 2 · (3 − w) log₂ n`, the cut's count advancing by at least `(3 − w) log₂ n`. -/
theorem forced_merge [NeZero n] {w : ℝ} {bath : ThermalBath} {R : Type*} [Fintype R]
    [DecidableEq R] (hcapR : (Fintype.card R : ℝ) ≤ (n : ℝ) ^ w) :
    (∀ (c : Matrix (Triple n) (Triple n) ℂ) (x : PrimeTorus) (a b : Triple n), a ≠ b →
        collapse s (fun y => coupledModes T.mode y c a b) x = 0) ∧
      labelInfo s T.mode (ProbDist.uniformOn Finset.univ Finset.univ_nonempty) =
        3 * Real.log (n : ℝ) ∧
      (∀ (J : ProbDist (R × Set.range (modeLabel s T.mode))) (absorb : R × _ → R) slot
          (proc : ThermodynamicProcess (Ω := R × Set.range (modeLabel s T.mode)) bath),
          sndDist J = labelDist s T.mode (ProbDist.uniformOn Finset.univ Finset.univ_nonempty) →
          proc.initial = J →
          proc.final = (pushDist absorb J).prod (ProbDist.pointMass slot) →
          bath.kT * ((3 - w) * Real.log (n : ℝ)) ≤ proc.heat) ∧
      (∀ {κ : Type*} [Fintype κ] [DecidableEq κ] (f : Triple n → κ),
          (Fintype.card κ : ℝ) ≤ (n : ℝ) ^ w → 2 ≤ n → w < 3 → ¬ Function.Injective f) ∧
      (∀ {κ : Type*} [Fintype κ] [DecidableEq κ] (f : Triple n → κ),
          (Fintype.card κ : ℝ) ≤ (n : ℝ) ^ w →
          (3 - w) * Real.logb 2 (n : ℝ) ≤ (readoutCount f).elapsed 1 2 ∧
          ∀ proc : ThermodynamicProcess (Ω := MergingRecord.Mem (Triple n) κ) bath,
            Implements ⟨(phaseWhole (Triple n)).T⟩ (readoutCut f) none 1 none proc →
            bath.kT * Real.log 2 * ((3 - w) * Real.logb 2 (n : ℝ)) ≤ proc.heat) := by
  have hn : 0 < n := Nat.pos_of_ne_zero (NeZero.ne n)
  refine ⟨fun c x a b hab => T.collapse_kills_cross c x hab, T.labelInfo_uniform,
    fun J absorb slot proc hJ hinit hfinal => ?_, fun f hcap h2 hw =>
      not_injective_of_exponent_lt h2 hw f hcap,
    fun f hcap => ⟨readout_elapsed_ge_exponent hn f hcap,
      fun proc himp => readout_heat_ge_exponent hn f hcap proc himp⟩⟩
  have h := absorb_heat_ge_label J absorb slot proc hinit hfinal
  have hinfo : shannonEntropy (sndDist J) = 3 * Real.log (n : ℝ) := by
    rw [hJ]; exact T.labelInfo_uniform
  have hRpos : (0 : ℝ) < Fintype.card R := by
    have := (fstDist J).card_pos; exact_mod_cast this
  have hlogR : Real.log (Fintype.card R : ℝ) ≤ w * Real.log (n : ℝ) := by
    rw [← Real.log_rpow (Nat.cast_pos.2 hn)]
    exact Real.log_le_log hRpos hcapR
  rw [hinfo] at h
  have hk := bath.kT_pos
  nlinarith

end TripleCoupling

/-- **THEOREM**. A `TripleCoupling` exists for every `n` and every finite cut: there are infinitely
many primes outside the cut. -/
theorem TripleCoupling.nonempty (n : ℕ) (s : Finset Nat.Primes) : Nonempty (TripleCoupling n s) := by
  have hinf : ((Set.univ : Set Nat.Primes) \ (s : Set Nat.Primes)).Infinite :=
    Set.infinite_univ.sdiff s.finite_toSet
  have := hinf.to_subtype
  let e : ℕ ↪ ↥((Set.univ : Set Nat.Primes) \ (s : Set Nat.Primes)) := Infinite.natEmbedding _
  let g : Fin 3 × Fin n ≃ Fin (3 * n) := finProdFinEquiv
  refine ⟨⟨fun a => (e (g a).val).1, fun a b h => ?_, fun a => (e (g a).val).2.2⟩⟩
  exact g.injective (Fin.ext (e.injective (Subtype.ext h)))

end

end Unification.RegistrationCore

#print axioms Unification.RegistrationCore.collapse_coupledModes
#print axioms Unification.RegistrationCore.collapse_coupledModes_apply
#print axioms Unification.RegistrationCore.labelInfo_le_log_card
#print axioms Unification.RegistrationCore.collapse_adds_at_most_label
#print axioms Unification.RegistrationCore.TripleCoupling.label_injective
#print axioms Unification.RegistrationCore.TripleCoupling.collapse_kills_cross
#print axioms Unification.RegistrationCore.TripleCoupling.labelInfo_uniform
#print axioms Unification.RegistrationCore.TripleCoupling.forced_merge
#print axioms Unification.RegistrationCore.TripleCoupling.nonempty
