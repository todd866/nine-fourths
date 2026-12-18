import Unification.RegistrationHeat.Oscillator
import Unification.RegistrationCoreCuts

/-!
# Light from the substrate: what the record does not measure

Premises 14 and 15 of `docs/ONTOLOGY.md`: light is a pattern of the infinite-dimensional
oscillatory substrate that the main record does not measure. It keeps no count, and it does not
interact with the record until it does, when it tends to be absorbed by matter. This module starts
from the substrate (the prime torus `PrimeTorus`, its reversible flow `primeFlow`, the collapse
`PrimeDuality.collapse` onto a finite cut `s`) and from the finite-cut record of
`TimeFromReversibleWhole` with its count `RegistrationCore.cutCount`. No spacetime, metric, null
ray or stress tensor is used.

**1. The unmeasured pattern on the prime torus.**
* `Unmeasured s k`: the pattern `χ_k` reaches a prime outside the cut `s`.
  `collapse_eq_zero_iff_unmeasured` (THEOREM): the cut's collapse annihilates `χ_k` exactly when
  `χ_k` is unmeasured; otherwise it keeps it with unit modulus.
* `ReadBy s g`: an observable that depends only on the phases the cut keeps.
  `collapse_readBy_mul` (THEOREM): the collapse of `g · f` is `g` times the collapse of `f`.
  `record_reads_no_light` (THEOREM): every observable of the record, multiplied by an unmeasured
  pattern, collapses to zero. The record reads nothing of the pattern, whatever it reads besides.
* `free_flow_readBy` (THEOREM): along the free flow of the substrate, the phases the cut keeps at
  any label are fixed by the phases it kept at the start; the unmeasured phases never enter them.
* `light_phase_carried` (THEOREM): along the flow the pattern's phase between labels `a` and `b`
  advances by `exp(i (b − a) ω_k)` from every state: what it carries does not depend on the state
  it meets. `light_flow_injective`: the flow loses nothing.

**2. A whole split by what its record reads.** A whole `W` and a map `π : Ω → R` onto the read
sector; the record `C.pull π` reads only through `π`. The rest of the state is the unread part.
* `Closed W π TR`: the read sector's next state is a function `TR` of its present state.
* `recordAtF_pull`, `cutCount_pull` (THEOREMS): when `Closed`, the record's state along every
  history is the record of the read sector alone, and, with `π` onto, the record's count is the
  count of the read sector alone (`light_adds_no_ticks`), and so is its heat ledger
  (`light_adds_no_heat`). The unread part adds no tick and no heat.
* `record_blind_iff` (THEOREM, the exact condition): from two states of the whole, every record
  that reads through `π` keeps the same history (any finite memory, any update) if and only if
  the read sector's history is the same from both; Boolean probe records already detect any
  difference. `Closed` gives it whenever the two states have the same read part.
* `skew_snd_injective` (THEOREM): in a skew product `(r, l) ↦ (TR r, TL r l)` with every `TL r`
  injective, the unread part after any number of steps fixes the unread part at the start: what
  it carries arrives whole.
* `count_zero_iff_no_collapse` (THEOREM): a cut's count does not advance over a stretch exactly
  when no step of the stretch merges a realised memory state. `unregistered_count_zero`,
  `unregistered_heat_zero`: a cut that reads a pattern without merging keeps count zero and
  exports no heat over every stretch. This is premise 0 (time is the count of collapses) applied
  to premise 15; it is restated here, not derived.

**3. Absorption.** Absorption is a step at which the read sector takes up the unread part.
* `cutCount_eq_of_reads_agree` (THEOREM): if a whole `W` and a whole `W'` give the record the
  same observations up to step `ka`, the two counts agree up to `ka + 1`. With `W'` the whole in
  which the light never reaches the read sector, the record's count up to absorption is the count
  without the light: the count does not advance for the light before it is absorbed.
* `Witness` (machine-checked): `Ω = Bool × Bool`, read sector `fst` (the registered mode),
  unread `snd` (the light). The free whole is the identity; the absorbing whole is the swap,
  which is reversible: the registered mode takes up the light and its old content leaves the
  record. With an overwrite record, `free_count_zero`: the free count is zero at every step;
  `absorb_count_one`, `absorb_count_two`: the absorbing count is `0` after one step and `1`
  after two: one bit at the absorption, none before. `absorb_heat_ge`: every implementation of
  the absorbing step on some realised branch exports at least `k_B T ln 2`.

**4. What arrives.**
* `received_over_emitted` (arithmetic): if the same `N` cycles are emitted over `ΔE` ticks of
  the emitter and received over `ΔA` ticks of the absorber, the received rate over the emitted
  rate is `ΔE / ΔA`. The physical input is that the cycles arrive whole (§1 and §2); the identity
  itself is arithmetic.
* `bitCost_eq_hbar_rate` (THEOREM, a restatement of `landauer_action`): the price of one
  registration is `ħ ln 2 ×` the thermal tick rate. COMPARISON: `E = ħ ω`, with the rate in
  place of `ω / 2π` and `ln 2` in place of `2π`.
* Resonance. `overlap k m T`: the mean over labels `[0, T]` of `χ_k · conj χ_m` along the flow,
  the reading of an arriving pattern `χ_k` by an absorber mode `χ_m`. `overlap_resonant`: it is
  `1` for every `T > 0` when `k = m`. `overlap_off_resonance`: when `k ≠ m` the two frequencies
  differ (unique factorisation, `frequency_injective`) and `‖overlap‖ ≤ 2 / (|ω_k − ω_m| T)`.
  `overlap_tendsto`: the long-label limit is `1` on resonance and `0` off it. Taking the overlap
  as the absorption amplitude is the modelling step (a reading, not a theorem).

**NOT SHOWN.** That a given physical light field is an unmeasured pattern in this sense (that is
premise 15); that absorption in a given material is a swap of this kind; a dynamics for the
absorption step from the oscillators alone.
-/

namespace Unification.RegistrationCore.LightSubstrate

open PrimeDuality TimeInfiniteD TimeFromReversibleWhole Finset TimeLineHull Filter
open scoped Topology

noncomputable section

attribute [local instance 10] Classical.propDecidable

/-! ## 1. The unmeasured pattern on the prime torus -/

/-- The pattern `χ_k` of the substrate is **unmeasured** by the cut `s`: it reaches a prime the
cut does not keep. -/
def Unmeasured (s : Finset Nat.Primes) (k : Nat.Primes →₀ ℤ) : Prop :=
  ¬ ((k.support : Set Nat.Primes) ⊆ s)

/-- **THEOREM**. The collapse onto the cut annihilates `χ_k` exactly when `χ_k` is unmeasured. -/
theorem collapse_eq_zero_iff_unmeasured (s : Finset Nat.Primes) (k : Nat.Primes →₀ ℤ)
    (x : PrimeTorus) :
    collapse s (fun y => (primeChar k y : ℂ)) x = 0 ↔ Unmeasured s k := by
  rw [collapse_primeChar]
  unfold Unmeasured
  by_cases h : (k.support : Set Nat.Primes) ⊆ s
  · simp only [h, ↓reduceIte, not_true_eq_false, iff_false]
    exact Circle.coe_ne_zero _
  · simp only [h, ↓reduceIte, not_false_eq_true]

/-- **THEOREM**. A measured pattern is kept by the collapse with unit modulus. -/
theorem norm_collapse_of_measured (s : Finset Nat.Primes) (k : Nat.Primes →₀ ℤ)
    (hk : ¬ Unmeasured s k) (x : PrimeTorus) :
    ‖collapse s (fun y => (primeChar k y : ℂ)) x‖ = 1 := by
  unfold Unmeasured at hk
  push Not at hk
  rw [collapse_primeChar]
  simp only [hk, ↓reduceIte]
  exact Circle.norm_coe _

/-- An observable `g` of the record: it depends only on the phases the cut `s` keeps. -/
def ReadBy (s : Finset Nat.Primes) (g : PrimeTorus → ℂ) : Prop :=
  ∀ x z, g (merge s x z) = g x

/-- **THEOREM**. The collapse of `g · f`, with `g` read by the cut, is `g` times the collapse of
`f`. -/
theorem collapse_readBy_mul (s : Finset Nat.Primes) {g : PrimeTorus → ℂ} (hg : ReadBy s g)
    (f : PrimeTorus → ℂ) (x : PrimeTorus) :
    collapse s (fun y => g y * f y) x = g x * collapse s f x := by
  unfold collapse
  simp only [hg x]
  exact MeasureTheory.integral_const_mul _ _

/-- **THEOREM** (the record reads nothing of the light). Every observable of the record times an
unmeasured pattern collapses to zero. -/
theorem record_reads_no_light (s : Finset Nat.Primes) {g : PrimeTorus → ℂ} (hg : ReadBy s g)
    {k : Nat.Primes →₀ ℤ} (hk : Unmeasured s k) (x : PrimeTorus) :
    collapse s (fun y => g y * (primeChar k y : ℂ)) x = 0 := by
  rw [collapse_readBy_mul s hg, (collapse_eq_zero_iff_unmeasured s k x).2 hk, mul_zero]

/-- **THEOREM** (the free flow does not mix the unmeasured phases into the kept ones). Two states
with the same kept phases have the same kept phases at every label of the flow. -/
theorem free_flow_readBy (s : Finset Nat.Primes) {x x' : PrimeTorus}
    (h : cutProj s x = cutProj s x') (t : ℝ) :
    cutProj s (x + primeFlow t) = cutProj s (x' + primeFlow t) := by
  funext p
  have hp := congrFun h p
  simp only [cutProj, Pi.add_apply] at hp ⊢
  rw [hp]

/-- **THEOREM** (carried whole). Along the flow, from every state, the pattern `χ_k` advances by
`exp(i (b − a) ω_k)` between the labels `a` and `b`. -/
theorem light_phase_carried (k : Nat.Primes →₀ ℤ) (x : PrimeTorus) (a b : ℝ) :
    (primeChar k (x + primeFlow b) : ℂ) =
      primeChar k (x + primeFlow a) * Complex.exp (Complex.I * ((b - a) * frequency k)) := by
  have hb : primeFlow b = primeFlow a + primeFlow (b - a) := by
    rw [Unification.Folds.primeFlow_sub]; abel
  rw [hb, ← add_assoc, primeChar_translate, Circle.coe_mul, primeChar_flow]
  push_cast; ring_nf

/-- **THEOREM**. The flow of the substrate loses nothing: at every label it is injective. -/
theorem light_flow_injective (t : ℝ) : Function.Injective (fun x : PrimeTorus => x + primeFlow t) :=
  add_left_injective _

/-! ## 2. A whole split by what its record reads -/

section Split

variable {Omega R O M : Type*} [Fintype M]

/-- The record `C` of the read sector, read from the whole through `π`. -/
def pull (C : FiniteCut R O M) (π : Omega → R) : FiniteCut Omega O M := ⟨C.obs ∘ π, C.u⟩

/-- The read sector is **closed**: its next state is fixed by its present state through `TR`; the
unread part of the whole does not drive it. -/
def Closed (W : ForwardWhole Omega) (π : Omega → R) (TR : R → R) : Prop :=
  ∀ w, π (W.T w) = TR (π w)

theorem Closed.iterate {W : ForwardWhole Omega} {π : Omega → R} {TR : R → R}
    (h : Closed W π TR) (k : ℕ) (w : Omega) : π (W.T^[k] w) = TR^[k] (π w) := by
  induction k generalizing w with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply, ih, h, ← Function.iterate_succ_apply]

theorem foldHistory_congr {Ω' : Type*} (C : FiniteCut R O M) (C' : FiniteCut Ω' O M)
    (hu : C'.u = C.u) (m₀ : M) : ∀ {t : ℕ} (h : Fin t → O),
    foldHistory C' m₀ h = foldHistory C m₀ h
  | 0, _ => rfl
  | t + 1, h => by
    change C'.u (foldHistory C' m₀ (prefixHistory h)) _ = C.u (foldHistory C m₀ (prefixHistory h)) _
    rw [foldHistory_congr C C' hu m₀ (prefixHistory h), hu]

theorem historyF_pull {W : ForwardWhole Omega} {π : Omega → R} {TR : R → R}
    (h : Closed W π TR) (C : FiniteCut R O M) (t : ℕ) (w : Omega) :
    historyF W (pull C π) t w = historyF ⟨TR⟩ C t (π w) := by
  funext i
  simp only [historyF, pull, Function.comp_apply, h.iterate]

/-- **THEOREM**. When the read sector is closed, the record's state along every history of the
whole is the record of the read sector alone. -/
theorem recordAtF_pull {W : ForwardWhole Omega} {π : Omega → R} {TR : R → R}
    (h : Closed W π TR) (C : FiniteCut R O M) (m₀ : M) (t : ℕ) (w : Omega) :
    recordAtF W (pull C π) m₀ t w = recordAtF ⟨TR⟩ C m₀ t (π w) := by
  unfold recordAtF
  rw [historyF_pull h]
  exact foldHistory_congr C (pull C π) rfl m₀ _

theorem realizedObs_pull {W : ForwardWhole Omega} {π : Omega → R} {TR : R → R}
    (h : Closed W π TR) (hs : Function.Surjective π) (C : FiniteCut R O M) (k : ℕ) :
    realizedObs W (pull C π) k = realizedObs ⟨TR⟩ C k := by
  unfold realizedObs
  have : (fun w => (pull C π).obs (W.T^[k] w)) = (fun r => C.obs ((⟨TR⟩ : ForwardWhole R).T^[k] r)) ∘ π := by
    funext w; simp [pull, h.iterate]
  rw [this, hs.range_comp]

theorem compatibleMem_pull {W : ForwardWhole Omega} {π : Omega → R} {TR : R → R}
    (h : Closed W π TR) (hs : Function.Surjective π) (C : FiniteCut R O M) (m₀ : M) (k : ℕ)
    (o : O) : compatibleMem W (pull C π) m₀ k o = compatibleMem ⟨TR⟩ C m₀ k o := by
  ext m
  rw [mem_compatibleMem, mem_compatibleMem]
  constructor
  · rintro ⟨w, h1, h2⟩
    refine ⟨π w, ?_, ?_⟩
    · rw [← recordAtF_pull h]; exact h1
    · simpa [pull, h.iterate] using h2
  · rintro ⟨r, h1, h2⟩
    obtain ⟨w, rfl⟩ := hs r
    refine ⟨w, ?_, ?_⟩
    · rw [recordAtF_pull h]; exact h1
    · simpa [pull, h.iterate] using h2

theorem stepMergedBits_pull {W : ForwardWhole Omega} {π : Omega → R} {TR : R → R}
    (h : Closed W π TR) (hs : Function.Surjective π) (C : FiniteCut R O M) (m₀ : M) (k : ℕ) :
    stepMergedBits W (pull C π) m₀ k = stepMergedBits ⟨TR⟩ C m₀ k := by
  have hat : ∀ o, stepMergedBitsAt W (pull C π) m₀ k o = stepMergedBitsAt ⟨TR⟩ C m₀ k o := by
    intro o
    simp only [stepMergedBitsAt, postUpdateMem, compatibleMem_pull h hs]
    rfl
  unfold stepMergedBits
  rw [realizedObs_pull h hs]
  simp only [hat]

theorem tickCount_eq {P : Type*} [Preorder P] {A B : TickCount P} (h : A.count = B.count) :
    A = B := by
  cases A; cases B; simp only at h; subst h; rfl

/-- **THEOREM** (the light adds no ticks). When the read sector is closed and `π` is onto, the
record's count on the whole is the count of the read sector alone. -/
theorem light_adds_no_ticks {W : ForwardWhole Omega} {π : Omega → R} {TR : R → R}
    (h : Closed W π TR) (hs : Function.Surjective π) (C : FiniteCut R O M) (m₀ : M) :
    cutCount W (pull C π) m₀ = cutCount ⟨TR⟩ C m₀ := by
  apply tickCount_eq
  funext t
  simp only [cutCount, updateCutTime, stepMergedBits_pull h hs]

/-- **THEOREM** (the light adds no heat). Under the same conditions the record's Landauer ledger
on the whole is the ledger of the read sector alone. -/
theorem light_adds_no_heat [DecidableEq M] (bath : Landauer.ThermalBath) {ħ : ℝ} (hħ : 0 < ħ)
    {W : ForwardWhole Omega} {π : Omega → R} {TR : R → R}
    (h : Closed W π TR) (hs : Function.Surjective π) (C : FiniteCut R O M) (m₀ : M) :
    cutHeat bath hħ W (pull C π) m₀ = cutHeat bath hħ ⟨TR⟩ C m₀ := by
  unfold cutHeat
  rw [light_adds_no_ticks h hs]

/-- A Boolean probe of the read sector: it records whether the read state is `r`. -/
def probe (r : R) : FiniteCut R Bool Bool := ⟨fun x => decide (x = r), fun _ o => o⟩

/-- An overwrite record holds the last observation. -/
theorem recordAtF_overwrite {W : ForwardWhole Omega} (C : FiniteCut Omega M M)
    (hu : ∀ m o, C.u m o = o) (m₀ : M) (k : ℕ) (w : Omega) :
    recordAtF W C m₀ (k + 1) w = C.obs (W.T^[k] w) := by
  change C.u _ (historyF W C (k + 1) w (Fin.last k)) = _
  rw [hu]
  rfl

/-- **THEOREM** (the exact condition for non-interaction). From two states `w`, `w'` of the whole,
every record that reads through `π` (any finite memory and observation type in `Type`, any update)
keeps the same history, if and only if every Boolean probe of the read sector does, if and only if the read sector's history is
the same from both. -/
theorem record_blind_iff (W : ForwardWhole Omega) (π : Omega → R) (w w' : Omega) :
    ((∀ (O M : Type) [Fintype M] (C : FiniteCut R O M) (m₀ : M) (t : ℕ),
        recordAtF W (pull C π) m₀ t w = recordAtF W (pull C π) m₀ t w') ↔
      ∀ (r : R) (t : ℕ), recordAtF W (pull (probe r) π) false t w =
        recordAtF W (pull (probe r) π) false t w') ∧
    ((∀ (r : R) (t : ℕ), recordAtF W (pull (probe r) π) false t w =
        recordAtF W (pull (probe r) π) false t w') ↔
      ∀ k, π (W.T^[k] w) = π (W.T^[k] w')) := by
  have key : (∀ k, π (W.T^[k] w) = π (W.T^[k] w')) →
      ∀ (O M : Type) [Fintype M] (C : FiniteCut R O M) (m₀ : M) (t : ℕ),
        recordAtF W (pull C π) m₀ t w = recordAtF W (pull C π) m₀ t w' := by
    intro hk O M _ C m₀ t
    unfold recordAtF
    congr 1
    funext i
    simp only [historyF, pull, Function.comp_apply, hk]
  have probe_imp : (∀ (r : R) (t : ℕ), recordAtF W (pull (probe r) π) false t w =
      recordAtF W (pull (probe r) π) false t w') → ∀ k, π (W.T^[k] w) = π (W.T^[k] w') := by
    intro hp k
    have h1 := hp (π (W.T^[k] w)) (k + 1)
    rw [recordAtF_overwrite (pull (probe _) π) (fun _ _ => rfl),
      recordAtF_overwrite (pull (probe _) π) (fun _ _ => rfl)] at h1
    simp only [pull, probe, Function.comp_apply, decide_true] at h1
    exact (of_decide_eq_true h1.symm).symm
  refine ⟨⟨fun h r t => h Bool Bool (probe r) false t, fun hp => key (probe_imp hp)⟩,
    ⟨probe_imp, fun hk r t => key hk Bool Bool (probe r) false t⟩⟩

/-- **THEOREM**. A closed read sector gives the condition of `record_blind_iff` for any two states
with the same read part: the unread part never changes what any record holds. -/
theorem closed_blind {W : ForwardWhole Omega} {π : Omega → R} {TR : R → R}
    (h : Closed W π TR) {w w' : Omega} (hw : π w = π w') (k : ℕ) :
    π (W.T^[k] w) = π (W.T^[k] w') := by
  rw [h.iterate, h.iterate, hw]

/-- The skew product: at each step the read part goes by `TR` and the unread part by `TL r`,
which may depend on the read part. -/
def skew {L : Type*} (TR : R → R) (TL : R → L → L) : ForwardWhole (R × L) :=
  ⟨fun p => (TR p.1, TL p.1 p.2)⟩

theorem skew_closed {L : Type*} (TR : R → R) (TL : R → L → L) : Closed (skew TR TL) Prod.fst TR :=
  fun _ => rfl

/-- **THEOREM** (what it carries arrives whole). If every `TL r` is injective, then for every read
part `r` and every number of steps, the unread part at the end fixes the unread part at the
start. -/
theorem skew_snd_injective {L : Type*} (TR : R → R) (TL : R → L → L)
    (hTL : ∀ r, Function.Injective (TL r)) (k : ℕ) (r : R) :
    Function.Injective (fun l => ((skew TR TL).T^[k] (r, l)).2) := by
  induction k generalizing r with
  | zero => intro a b h; simpa using h
  | succ k ih =>
    intro a b h
    simp only [Function.iterate_succ_apply] at h
    exact hTL r (ih (TR r) h)

/-- **THEOREM**. The skew product loses nothing when `TR` and every `TL r` are injective. -/
theorem skew_injective {L : Type*} (TR : R → R) (TL : R → L → L) (hTR : Function.Injective TR)
    (hTL : ∀ r, Function.Injective (TL r)) : Function.Injective (skew TR TL).T := by
  rintro ⟨r, l⟩ ⟨r', l'⟩ h
  simp only [skew, Prod.mk.injEq] at h
  obtain ⟨h1, h2⟩ := h
  have hr := hTR h1
  subst hr
  rw [hTL r h2]

end Split

/-! ### The count of a pattern that is not registered -/

section Unregistered

variable {Omega O M : Type*} [Fintype M]

/-- **THEOREM**. Over a stretch `[p, q]`, a cut's count does not advance exactly when no step of
the stretch merges a realised memory state. -/
theorem count_zero_iff_no_collapse (W : ForwardWhole Omega) (C : FiniteCut Omega O M) (m₀ : M)
    {p q : ℕ} (hpq : p ≤ q) :
    (cutCount W C m₀).elapsed p q = 0 ↔
      ∀ k, p ≤ k → k < q → ∀ o ∈ realizedObs W C k,
        Set.InjOn (fun m => C.u m o) (compatibleMem W C m₀ k o : Set M) := by
  have hel : (cutCount W C m₀).elapsed p q = ∑ k ∈ Finset.Ico p q, stepMergedBits W C m₀ k := by
    simp only [TickCount.elapsed, cutCount, updateCutTime]
    rw [Finset.sum_Ico_eq_sub _ hpq]
  rw [hel, Finset.sum_eq_zero_iff_of_nonneg (fun k _ => stepMergedBits_nonneg W C m₀ k)]
  constructor
  · intro h k hp hq
    exact (stepMergedBits_eq_zero_iff W C m₀ k).1 (h k (Finset.mem_Ico.2 ⟨hp, hq⟩))
  · intro h k hk
    obtain ⟨hp, hq⟩ := Finset.mem_Ico.1 hk
    exact (stepMergedBits_eq_zero_iff W C m₀ k).2 (h k hp hq)

/-- **THEOREM** (timeless). A cut that reads a pattern without merging keeps count zero over every
stretch. -/
theorem unregistered_count_zero (W : ForwardWhole Omega) (C : FiniteCut Omega O M)
    (hSlice : ∀ o : O, Function.Injective (fun m => C.u m o)) (m₀ : M) (p q : ℕ) :
    (cutCount W C m₀).elapsed p q = 0 := by
  simp [TickCount.elapsed, cutCount, sliceInjective_updateCutTime_eq_zero W C hSlice m₀]

/-- **THEOREM** (it pays no clock). Such a cut's ledger exports no heat over any stretch. -/
theorem unregistered_heat_zero [DecidableEq M] (bath : Landauer.ThermalBath) {ħ : ℝ} (hħ : 0 < ħ)
    (W : ForwardWhole Omega) (C : FiniteCut Omega O M)
    (hSlice : ∀ o : O, Function.Injective (fun m => C.u m o)) (m₀ : M) {p q : ℕ} (hpq : p ≤ q) :
    (cutHeat bath hħ W C m₀).heat q - (cutHeat bath hħ W C m₀).heat p = 0 :=
  (cutHeat bath hħ W C m₀).paid_only_registered p q hpq (unregistered_count_zero W C hSlice m₀ p q)

end Unregistered

/-! ## 3. Absorption -/

section Absorption

variable {Omega O M : Type*} [Fintype M]

theorem historyF_eq_of_reads_agree {W W' : ForwardWhole Omega} {C : FiniteCut Omega O M}
    {ka : ℕ} (h : ∀ w k, k ≤ ka → C.obs (W.T^[k] w) = C.obs (W'.T^[k] w)) {t : ℕ}
    (ht : t ≤ ka + 1) (w : Omega) : historyF W C t w = historyF W' C t w := by
  funext i
  exact h w i.val (by omega)

/-- **THEOREM** (no tick for the light before it is absorbed). If two wholes give the record the
same observations at every step up to `ka`, the record's counts agree at every step up to
`ka + 1`. -/
theorem cutCount_eq_of_reads_agree {W W' : ForwardWhole Omega} (C : FiniteCut Omega O M) (m₀ : M)
    {ka : ℕ} (h : ∀ w k, k ≤ ka → C.obs (W.T^[k] w) = C.obs (W'.T^[k] w)) {t : ℕ}
    (ht : t ≤ ka + 1) : (cutCount W C m₀).count t = (cutCount W' C m₀).count t := by
  simp only [cutCount, updateCutTime]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hk' : k ≤ ka := by have := Finset.mem_range.1 hk; omega
  have hrec : ∀ w, recordAtF W C m₀ k w = recordAtF W' C m₀ k w := fun w => by
    unfold recordAtF; rw [historyF_eq_of_reads_agree h (by omega) w]
  have hcomp : ∀ o, compatibleMem W C m₀ k o = compatibleMem W' C m₀ k o := fun o => by
    ext m
    rw [mem_compatibleMem, mem_compatibleMem]
    simp only [hrec, h _ k hk']
  have hreal : realizedObs W C k = realizedObs W' C k := by
    unfold realizedObs
    congr 1
    funext w
    exact h w k hk'
  unfold stepMergedBits
  rw [hreal]
  simp only [stepMergedBitsAt, postUpdateMem, hcomp]

end Absorption

/-! ### The witness: absorption as a swap -/

namespace Witness

/-- The whole in which the light passes: nothing moves between the sectors. -/
def free : ForwardWhole (Bool × Bool) := ⟨id⟩

/-- The absorbing whole: the registered mode (first) takes up the light (second); its old content
leaves the record. The step is a bijection. -/
def absorb : ForwardWhole (Bool × Bool) := ⟨Prod.swap⟩

theorem absorb_bijective : Function.Bijective absorb.T :=
  Function.Involutive.bijective Prod.swap_swap

/-- The overwrite record of the registered mode. -/
def rec : FiniteCut (Bool × Bool) Bool Bool := ⟨Prod.fst, fun _ o => o⟩

theorem reads_agree_zero : ∀ w k, k ≤ 0 → rec.obs (absorb.T^[k] w) = rec.obs (free.T^[k] w) := by
  intro w k hk
  have : k = 0 := by omega
  subst this; rfl

theorem injOn_of_subsingleton {s : Set Bool} (hs : s.Subsingleton) (f : Bool → Bool) :
    Set.InjOn f s := fun _ ha _ hb _ => hs ha hb

theorem free_iterate (k : ℕ) (w : Bool × Bool) : free.T^[k] w = w := by
  simp [free]

theorem stepMergedBits_zero_of_sub {W : ForwardWhole (Bool × Bool)} {k : ℕ}
    (h : ∀ o, ((compatibleMem W rec false k o : Finset Bool) : Set Bool).Subsingleton) :
    stepMergedBits W rec false k = 0 :=
  (stepMergedBits_eq_zero_iff W rec false k).2 fun o _ => injOn_of_subsingleton (h o) _

theorem compat_zero_sub (W : ForwardWhole (Bool × Bool)) (o : Bool) :
    ((compatibleMem W rec false 0 o : Finset Bool) : Set Bool).Subsingleton := by
  intro a ha b hb
  rw [Finset.mem_coe, mem_compatibleMem] at ha hb
  obtain ⟨_, rfl, _⟩ := ha
  obtain ⟨_, rfl, _⟩ := hb
  rfl

/-- **THEOREM**. In the free whole the record's count is zero at every step: the passing light is
never registered. -/
theorem free_count_zero (t : ℕ) : (cutCount free rec false).count t = 0 := by
  simp only [cutCount, updateCutTime]
  refine Finset.sum_eq_zero fun k _ => ?_
  refine stepMergedBits_zero_of_sub fun o => ?_
  cases k with
  | zero => exact compat_zero_sub _ o
  | succ k =>
    intro a ha b hb
    rw [Finset.mem_coe, mem_compatibleMem] at ha hb
    obtain ⟨w, rfl, hw⟩ := ha
    obtain ⟨w', rfl, hw'⟩ := hb
    rw [recordAtF_overwrite rec (fun _ _ => rfl), recordAtF_overwrite rec (fun _ _ => rfl)]
    simp only [free_iterate, rec] at hw hw' ⊢
    rw [hw, hw']

theorem compat_absorb_one (o : Bool) : compatibleMem absorb rec false 1 o = Finset.univ := by
  ext m
  simp only [Finset.mem_univ, iff_true]
  rw [mem_compatibleMem]
  refine ⟨(m, o), ?_, rfl⟩
  rw [recordAtF_overwrite rec (fun _ _ => rfl)]
  rfl

theorem stepMergedBitsAt_absorb_one (o : Bool) : stepMergedBitsAt absorb rec false 1 o = 1 := by
  unfold stepMergedBitsAt
  have hpost : postUpdateMem absorb rec false 1 o = {o} := by
    unfold postUpdateMem
    rw [compat_absorb_one]
    ext m; simp [rec]
  rw [hpost, compat_absorb_one]
  simp

theorem stepMergedBits_absorb_one : stepMergedBits absorb rec false 1 = 1 := by
  have hreal : true ∈ realizedObs absorb rec 1 := ⟨(false, true), rfl⟩
  apply le_antisymm
  · unfold stepMergedBits
    apply csSup_le (Set.Nonempty.image _ ⟨true, hreal⟩)
    rintro _ ⟨o, _, rfl⟩
    exact (stepMergedBitsAt_absorb_one o).le
  · rw [← stepMergedBitsAt_absorb_one true]
    exact stepMergedBitsAt_le_stepMergedBits absorb rec false 1 hreal

/-- **THEOREM**. Before the absorbing step the record's count is zero. -/
theorem absorb_count_one : (cutCount absorb rec false).count 1 = 0 := by
  simp only [cutCount, updateCutTime, Finset.sum_range_one]
  exact stepMergedBits_zero_of_sub (compat_zero_sub _)

/-- **THEOREM** (the count advances at absorption). After the absorbing step the record's count
is one bit. -/
theorem absorb_count_two : (cutCount absorb rec false).count 2 = 1 := by
  have h := absorb_count_one
  simp only [cutCount] at h ⊢
  rw [updateCutTime_succ, h, stepMergedBits_absorb_one, zero_add]

/-- **THEOREM** (the heat at absorption). At the absorbing step some realised branch makes every
implementing process export at least `k_B T ln 2`, while the free whole's record pays nothing over
any stretch. -/
theorem absorb_heat_ge (bath : Landauer.ThermalBath) :
    (∃ o ∈ realizedObs absorb rec 1, ∀ proc : Landauer.ThermodynamicProcess (Ω := Bool) bath,
      Implements absorb rec false 1 o proc → bath.kT * Real.log 2 ≤ proc.heat) ∧
    ∀ p q, (cutCount free rec false).elapsed p q = 0 := by
  refine ⟨?_, fun p q => by simp [TickCount.elapsed, free_count_zero]⟩
  obtain ⟨o, ho, h⟩ := cut_step_heat_ge bath absorb rec false 1
  refine ⟨o, ho, fun proc himp => ?_⟩
  have h1 := h proc himp
  have hel : (cutCount absorb rec false).elapsed 1 (1 + 1) = 1 := by
    simp only [TickCount.elapsed]
    rw [absorb_count_one, absorb_count_two]; norm_num
  rw [hel, mul_one] at h1
  exact h1

/-- **THEOREM** (the light-free count up to absorption). The absorbing and free wholes give the
record the same counts at steps `0` and `1`; they first differ after the absorbing step. -/
theorem counts_agree_until : ∀ t ≤ 1, (cutCount absorb rec false).count t =
    (cutCount free rec false).count t :=
  fun _ ht => cutCount_eq_of_reads_agree rec false reads_agree_zero ht

end Witness

/-! ## 4. What arrives -/

/-- Arithmetic: the same `N` cycles over `ΔE` emitter ticks and `ΔA` absorber ticks give a received
rate over emitted rate of `ΔE / ΔA`. -/
theorem received_over_emitted {N ΔE ΔA : ℝ} (hN : 0 < N) (hE : 0 < ΔE) (hA : 0 < ΔA) :
    (N / ΔA) / (N / ΔE) = ΔE / ΔA := by
  field_simp

/-- **THEOREM** (restatement of `landauer_action`). The price of one registration is `ħ ln 2` times
the thermal tick rate. -/
theorem bitCost_eq_hbar_rate {P : Type*} [Preorder P] (R : RegistrationHeat P) :
    R.bitCost = R.ħ * Real.log 2 * R.tickRate := by
  have := R.ħ_pos.ne'
  unfold RegistrationHeat.bitCost RegistrationHeat.tickRate
  field_simp

/-- The reading of an arriving pattern `χ_k` by an absorber mode `χ_m`: the mean over labels
`[0, T]` along the flow of `χ_k · conj χ_m`. -/
def overlap (k m : Nat.Primes →₀ ℤ) (T : ℝ) : ℂ :=
  timeAvg (fun t => (primeChar k (primeFlow t) : ℂ) * starRingEnd ℂ (primeChar m (primeFlow t))) T

theorem overlap_eq (k m : Nat.Primes →₀ ℤ) (T : ℝ) :
    overlap k m T = timeAvg (fun t => Complex.exp (Complex.I * (frequency (k - m) * t))) T := by
  unfold overlap
  congr 1
  funext t
  rw [primeChar_mul_conj, primeChar_flow, mul_comm (t : ℂ)]

/-- **THEOREM** (on resonance). When the arriving pattern is the absorber's mode, the overlap is
`1` over every stretch of labels. -/
theorem overlap_resonant (k : Nat.Primes →₀ ℤ) {T : ℝ} (hT : 0 < T) : overlap k k T = 1 := by
  rw [overlap_eq, sub_self]
  have : (fun t : ℝ => Complex.exp (Complex.I * ((frequency (0 : Nat.Primes →₀ ℤ) : ℂ) * t))) =
      fun _ => (1 : ℂ) := by
    funext t; simp [frequency_eq_sum]
  rw [this, timeAvg_const hT]

theorem norm_timeAvg_exp_le {w : ℝ} (hw : w ≠ 0) {T : ℝ} (hT : 0 < T) :
    ‖timeAvg (fun t => Complex.exp (Complex.I * (w * t))) T‖ ≤ 2 / (|w| * T) := by
  have hwI : Complex.I * w ≠ 0 := by
    intro h
    have h2 : (w : ℂ).re = 0 := by simpa using congrArg Complex.im h
    exact hw (by exact_mod_cast h2)
  have he : (fun t : ℝ => Complex.exp (Complex.I * (w * t))) =
      fun t : ℝ => Complex.exp (Complex.I * w * t) := by
    funext t; ring_nf
  have havg : timeAvg (fun t : ℝ => Complex.exp (Complex.I * (w * t))) T =
      T⁻¹ • ((Complex.exp (Complex.I * w * T) - 1) / (Complex.I * w)) := by
    simp only [timeAvg, he, integral_exp_mul_complex hwI]
    simp
  have hnorm : ‖Complex.exp (Complex.I * w * T)‖ = 1 := by
    rw [Complex.norm_exp]
    have hre : (Complex.I * w * T).re = 0 := by simp [Complex.mul_re]
    rw [hre, Real.exp_zero]
  rw [havg]
  have hwabs : ‖(w : ℂ)‖ = |w| := by simp
  simp only [norm_smul, norm_div, Complex.norm_mul, Complex.norm_I, one_mul, hwabs,
    Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hT)]
  have hw' : 0 < |w| := abs_pos.2 hw
  calc T⁻¹ * (‖Complex.exp (Complex.I * w * T) - 1‖ / |w|)
      ≤ T⁻¹ * ((‖Complex.exp (Complex.I * w * T)‖ + ‖(1:ℂ)‖) / |w|) := by
        gcongr; exact norm_sub_le _ _
    _ = 2 / (|w| * T) := by
        rw [hnorm, norm_one]; ring

/-- **THEOREM** (off resonance). When the arriving pattern is not the absorber's mode, their
frequencies differ and the overlap over `[0, T]` is at most `2 / (|ω_k − ω_m| T)`. -/
theorem overlap_off_resonance {k m : Nat.Primes →₀ ℤ} (hkm : k ≠ m) {T : ℝ} (hT : 0 < T) :
    frequency k ≠ frequency m ∧
      ‖overlap k m T‖ ≤ 2 / (|frequency k - frequency m| * T) := by
  have hne : frequency k ≠ frequency m := fun h => hkm (frequency_injective h)
  refine ⟨hne, ?_⟩
  have hw : frequency (k - m) ≠ 0 := by rw [frequency_sub]; exact sub_ne_zero.2 hne
  rw [overlap_eq]
  calc _ ≤ 2 / (|frequency (k - m)| * T) := norm_timeAvg_exp_le hw hT
    _ = _ := by rw [frequency_sub]

/-- **THEOREM** (resonance, the long-label limit). The overlap tends to `1` when the arriving
pattern is the absorber's mode and to `0` otherwise. -/
theorem overlap_tendsto (k m : Nat.Primes →₀ ℤ) :
    Tendsto (overlap k m) atTop (𝓝 (if k = m then 1 else 0)) :=
  flow_orthogonal k m

end

end Unification.RegistrationCore.LightSubstrate

#print axioms Unification.RegistrationCore.LightSubstrate.collapse_eq_zero_iff_unmeasured
#print axioms Unification.RegistrationCore.LightSubstrate.norm_collapse_of_measured
#print axioms Unification.RegistrationCore.LightSubstrate.collapse_readBy_mul
#print axioms Unification.RegistrationCore.LightSubstrate.record_reads_no_light
#print axioms Unification.RegistrationCore.LightSubstrate.free_flow_readBy
#print axioms Unification.RegistrationCore.LightSubstrate.light_phase_carried
#print axioms Unification.RegistrationCore.LightSubstrate.light_flow_injective
#print axioms Unification.RegistrationCore.LightSubstrate.Closed.iterate
#print axioms Unification.RegistrationCore.LightSubstrate.foldHistory_congr
#print axioms Unification.RegistrationCore.LightSubstrate.historyF_pull
#print axioms Unification.RegistrationCore.LightSubstrate.recordAtF_pull
#print axioms Unification.RegistrationCore.LightSubstrate.realizedObs_pull
#print axioms Unification.RegistrationCore.LightSubstrate.compatibleMem_pull
#print axioms Unification.RegistrationCore.LightSubstrate.stepMergedBits_pull
#print axioms Unification.RegistrationCore.LightSubstrate.tickCount_eq
#print axioms Unification.RegistrationCore.LightSubstrate.light_adds_no_ticks
#print axioms Unification.RegistrationCore.LightSubstrate.light_adds_no_heat
#print axioms Unification.RegistrationCore.LightSubstrate.recordAtF_overwrite
#print axioms Unification.RegistrationCore.LightSubstrate.record_blind_iff
#print axioms Unification.RegistrationCore.LightSubstrate.closed_blind
#print axioms Unification.RegistrationCore.LightSubstrate.skew_closed
#print axioms Unification.RegistrationCore.LightSubstrate.skew_snd_injective
#print axioms Unification.RegistrationCore.LightSubstrate.skew_injective
#print axioms Unification.RegistrationCore.LightSubstrate.count_zero_iff_no_collapse
#print axioms Unification.RegistrationCore.LightSubstrate.unregistered_count_zero
#print axioms Unification.RegistrationCore.LightSubstrate.unregistered_heat_zero
#print axioms Unification.RegistrationCore.LightSubstrate.historyF_eq_of_reads_agree
#print axioms Unification.RegistrationCore.LightSubstrate.cutCount_eq_of_reads_agree
#print axioms Unification.RegistrationCore.LightSubstrate.Witness.absorb_bijective
#print axioms Unification.RegistrationCore.LightSubstrate.Witness.reads_agree_zero
#print axioms Unification.RegistrationCore.LightSubstrate.Witness.injOn_of_subsingleton
#print axioms Unification.RegistrationCore.LightSubstrate.Witness.free_iterate
#print axioms Unification.RegistrationCore.LightSubstrate.Witness.stepMergedBits_zero_of_sub
#print axioms Unification.RegistrationCore.LightSubstrate.Witness.compat_zero_sub
#print axioms Unification.RegistrationCore.LightSubstrate.Witness.free_count_zero
#print axioms Unification.RegistrationCore.LightSubstrate.Witness.compat_absorb_one
#print axioms Unification.RegistrationCore.LightSubstrate.Witness.stepMergedBitsAt_absorb_one
#print axioms Unification.RegistrationCore.LightSubstrate.Witness.stepMergedBits_absorb_one
#print axioms Unification.RegistrationCore.LightSubstrate.Witness.absorb_count_one
#print axioms Unification.RegistrationCore.LightSubstrate.Witness.absorb_count_two
#print axioms Unification.RegistrationCore.LightSubstrate.Witness.absorb_heat_ge
#print axioms Unification.RegistrationCore.LightSubstrate.Witness.counts_agree_until
#print axioms Unification.RegistrationCore.LightSubstrate.received_over_emitted
#print axioms Unification.RegistrationCore.LightSubstrate.bitCost_eq_hbar_rate
#print axioms Unification.RegistrationCore.LightSubstrate.overlap_eq
#print axioms Unification.RegistrationCore.LightSubstrate.overlap_resonant
#print axioms Unification.RegistrationCore.LightSubstrate.norm_timeAvg_exp_le
#print axioms Unification.RegistrationCore.LightSubstrate.overlap_off_resonance
#print axioms Unification.RegistrationCore.LightSubstrate.overlap_tendsto
