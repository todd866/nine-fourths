import Chapters.S3_DimensionalThermo

/-!
# Chapter 4: Hysteresis Programs and Entangled Anchor–Substrate Machines

Unification is not a low-dimensional memoryless equation: it is a composition of unclocked
stateful programs where a low-dimensional hysteretic anchor is bidirectionally entangled with an
arbitrarily high-dimensional reversible substrate.

## Main results

- **Stateful programs & exponential lower bound:**
  `HysteresisProg`, `card_state_ge_of_distinguishable` (Myhill–Nerode),
  `latchProg_not_memoryless`, `bankProg_state_lower_bound` (`2 ^ n ≤ |τ|`),
  `fixed_dim_capacity_fails`, `fixed_dim_direct_map_merges`.
- **Closed holds (0 ticks) vs. open hysteresis cycles (2 ticks):**
  `closed_hold_zero_ticks_preserves_state`, `open_hysteresis_cycle_ticks_and_heat`. A switch pays for the uncertainty that it
  overwrites (`switch_heat_ge_overwritten`): `k_B T ln 2` when it cannot predict the bit, and nothing when it can read it.
- **Entangled anchor–substrate machines (`EntangledAnchorMachine`):**
  `silent_subroutine_eq_iterate`, `programmableDelayMachine`, `programmable_metatime_decoupling`,
  `anchor_not_autonomous`, `substrate_not_autonomous`, `hysteresis_reprograms_upstream`,
  `bidirectional_entanglement_witness`.
- **Tick-triggered tape dilation into `InjectiveWhole`:**
  `tickDilatedStep_injective`, `tickDilatedWhole_hasIntrinsicForwardArrow`,
  `tickDilated_projects_to_jointStep`, `tickDilated_tape_length_eq_tickCount`.

All proofs use only Lean's standard foundations (`propext`, `Classical.choice`, `Quot.sound`).
-/

namespace DimensionalUnification.S4

open DimensionalUnification.S0 DimensionalUnification.S2 DimensionalUnification.S3
open scoped BigOperators

noncomputable section

/-! ## Section 1: Two-Threshold Hysteresis Latch and Stateful Programs -/

/-- A two-threshold hysteresis latch: sets to `true` at `θ_hi ≤ u`, resets to `false` at
`u ≤ θ_lo`, and carries its stored bit forward inside the open deadband `(θ_lo, θ_hi)`. -/
def latchStep (θ_lo θ_hi u : ℝ) (b : Bool) : Bool :=
  if θ_hi ≤ u then true else if u ≤ θ_lo then false else b

theorem latchStep_hold_eq_id {θ_lo θ_hi u : ℝ} (hlo : θ_lo < u) (hhi : u < θ_hi) (b : Bool) :
    latchStep θ_lo θ_hi u b = b := by
  simp [latchStep, not_le_of_gt hlo, not_le_of_gt hhi]

/-- An unclocked stateful program over metatime input histories `List α`. -/
structure HysteresisProg (σ α β : Type*) where
  init : σ
  step : σ → α → σ × β

namespace HysteresisProg

variable {σ τ α β : Type*}

def runFrom (P : HysteresisProg σ α β) : σ → List α → σ × List β
  | s, [] => (s, [])
  | s, a :: as =>
    let p := P.step s a
    let r := P.runFrom p.1 as
    (r.1, p.2 :: r.2)

def run (P : HysteresisProg σ α β) (xs : List α) : List β := (P.runFrom P.init xs).2
def stateAfter (P : HysteresisProg σ α β) (xs : List α) : σ := (P.runFrom P.init xs).1

@[simp] theorem runFrom_nil (P : HysteresisProg σ α β) (s : σ) : P.runFrom s [] = (s, []) := rfl

@[simp] theorem runFrom_cons (P : HysteresisProg σ α β) (s : σ) (a : α) (as : List α) :
    P.runFrom s (a :: as) =
      ((P.runFrom (P.step s a).1 as).1, (P.step s a).2 :: (P.runFrom (P.step s a).1 as).2) := rfl

theorem runFrom_length (P : HysteresisProg σ α β) (s : σ) (xs : List α) :
    (P.runFrom s xs).2.length = xs.length := by
  induction xs generalizing s with
  | nil => rfl
  | cons a as ih => simp [ih]

@[simp] theorem run_length (P : HysteresisProg σ α β) (xs : List α) :
    (P.run xs).length = xs.length := P.runFrom_length P.init xs

theorem runFrom_append (P : HysteresisProg σ α β) (s : σ) (xs ys : List α) :
    P.runFrom s (xs ++ ys) =
      ((P.runFrom (P.runFrom s xs).1 ys).1,
       (P.runFrom s xs).2 ++ (P.runFrom (P.runFrom s xs).1 ys).2) := by
  induction xs generalizing s with
  | nil => simp
  | cons a as ih => simp [ih]

theorem run_append (P : HysteresisProg σ α β) (xs ys : List α) :
    P.run (xs ++ ys) = P.run xs ++ (P.runFrom (P.stateAfter xs) ys).2 := by
  unfold run stateAfter; rw [runFrom_append]

theorem stateAfter_append (P : HysteresisProg σ α β) (xs ys : List α) :
    P.stateAfter (xs ++ ys) = (P.runFrom (P.stateAfter xs) ys).1 := by
  unfold stateAfter; rw [runFrom_append]

theorem run_drop_append (P : HysteresisProg σ α β) (xs ys : List α) :
    (P.run (xs ++ ys)).drop xs.length = (P.runFrom (P.stateAfter xs) ys).2 := by
  rw [run_append, ← P.run_length xs, List.drop_left]

def IsMemorylessEquation (P : HysteresisProg σ α β) : Prop :=
  ∃ f : α → β, ∀ xs : List α, P.run xs = xs.map f

def PairwiseDistinguishable (P : HysteresisProg σ α β) {k : ℕ} (w : Fin k → List α) : Prop :=
  ∀ i j : Fin k, i ≠ j →
    ∃ z : List α,
      (P.run (w i ++ z)).drop (w i).length ≠ (P.run (w j ++ z)).drop (w j).length

/-- **Myhill–Nerode lower bound:** `k` pairwise distinguishable metatime prefixes force at
least `k` internal states in every equivalent finite-state program. -/
theorem card_state_ge_of_distinguishable [Fintype τ]
    {P : HysteresisProg σ α β} {Q : HysteresisProg τ α β}
    {k : ℕ} {w : Fin k → List α} (hdist : P.PairwiseDistinguishable w)
    (heq : ∀ xs : List α, Q.run xs = P.run xs) :
    k ≤ Fintype.card τ := by
  have hinj : Function.Injective (fun i : Fin k => Q.stateAfter (w i)) := by
    intro i j hij
    dsimp only at hij
    by_contra hne
    obtain ⟨z, hz⟩ := hdist i j hne
    apply hz
    rw [← heq (w i ++ z), ← heq (w j ++ z), Q.run_drop_append, Q.run_drop_append, hij]
  simpa using Fintype.card_le_of_injective _ hinj

theorem not_memoryless_of_two_distinguishable {P : HysteresisProg σ α β}
    {w : Fin 2 → List α} (hdist : P.PairwiseDistinguishable w) :
    ¬ P.IsMemorylessEquation := by
  rintro ⟨f, hf⟩
  let Q : HysteresisProg Unit α β := ⟨(), fun s a => (s, f a)⟩
  have hQrun : ∀ s : Unit, ∀ xs : List α, Q.runFrom s xs = (s, xs.map f) := by
    intro s xs; induction xs generalizing s with
    | nil => rfl
    | cons a as ih => simp [Q, ih]
  have hcard : 2 ≤ Fintype.card Unit :=
    card_state_ge_of_distinguishable hdist (fun xs => by
      change (Q.runFrom () xs).2 = P.run xs; rw [hQrun, hf])
  simp at hcard

end HysteresisProg

def latchProg (θ_lo θ_hi : ℝ) (b₀ : Bool) : HysteresisProg Bool ℝ Bool where
  init := b₀
  step b u := let b' := latchStep θ_lo θ_hi u b; (b', b')

def bankProg (θ_lo θ_hi : ℝ) (n : ℕ) (b₀ : Fin n → Bool) :
    HysteresisProg (Fin n → Bool) (Fin n → ℝ) (Fin n → Bool) where
  init := b₀
  step b u := let b' := fun i => latchStep θ_lo θ_hi (u i) (b i); (b', b')

/-- A single nontrivial hysteresis latch (`θ_lo < θ_hi`) equals no memoryless equation. -/
theorem latchProg_not_memoryless {θ_lo θ_hi : ℝ} (hlt : θ_lo < θ_hi) (b₀ : Bool) :
    ¬ (latchProg θ_lo θ_hi b₀).IsMemorylessEquation := by
  let w : Fin 2 → List ℝ := fun i => if i = 0 then [θ_lo] else [θ_hi]
  have hmid_lo : θ_lo < (θ_lo + θ_hi) / 2 := by linarith
  have hmid_hi : (θ_lo + θ_hi) / 2 < θ_hi := by linarith
  refine HysteresisProg.not_memoryless_of_two_distinguishable (w := w) ?_
  intro i j hij
  refine ⟨[(θ_lo + θ_hi) / 2], ?_⟩
  fin_cases i <;> fin_cases j
  · exact (hij rfl).elim
  · simp [w, latchProg, HysteresisProg.run, HysteresisProg.runFrom,
      latchStep, not_le_of_gt hlt, not_le_of_gt hmid_lo, not_le_of_gt hmid_hi]
  · simp [w, latchProg, HysteresisProg.run, HysteresisProg.runFrom,
      latchStep, not_le_of_gt hlt, not_le_of_gt hmid_lo, not_le_of_gt hmid_hi]
  · exact (hij rfl).elim

/-- **Exponential state lower bound:** an `n`-latch hysteresis bank requires `≥ 2^n` internal
states in every equivalent finite-state program. -/
theorem bankProg_state_lower_bound {τ : Type*} [Fintype τ]
    {θ_lo θ_hi : ℝ} (hlt : θ_lo < θ_hi) (n : ℕ) (b₀ : Fin n → Bool)
    (Q : HysteresisProg τ (Fin n → ℝ) (Fin n → Bool))
    (heq : ∀ xs, Q.run xs = (bankProg θ_lo θ_hi n b₀).run xs) :
    2 ^ n ≤ Fintype.card τ := by
  let e : Fin (2 ^ n) ≃ (Fin n → Bool) := (Fintype.equivFinOfCardEq (by simp)).symm
  let w : Fin (2 ^ n) → List (Fin n → ℝ) :=
    fun k => [fun i => if e k i then θ_hi else θ_lo]
  have hmid_lo : θ_lo < (θ_lo + θ_hi) / 2 := by linarith
  have hmid_hi : (θ_lo + θ_hi) / 2 < θ_hi := by linarith
  have hhold : ∀ c : Fin n → Bool,
      (fun i => latchStep θ_lo θ_hi ((θ_lo + θ_hi) / 2) (c i)) = c := fun c =>
    funext fun i => latchStep_hold_eq_id hmid_lo hmid_hi (c i)
  have hprog : ∀ c : Fin n → Bool,
      (fun i => latchStep θ_lo θ_hi (if c i then θ_hi else θ_lo) (b₀ i)) = c := fun c =>
    funext fun i => by cases hc : c i <;> simp [latchStep, not_le_of_gt hlt]
  have hdist : (bankProg θ_lo θ_hi n b₀).PairwiseDistinguishable w := by
    intro j₁ j₂ hne
    refine ⟨[fun _ => (θ_lo + θ_hi) / 2], ?_⟩
    simp only [w, HysteresisProg.run_drop_append, HysteresisProg.stateAfter,
      HysteresisProg.runFrom_cons, HysteresisProg.runFrom_nil, bankProg, hprog, hhold]
    intro h
    exact hne (e.injective (List.cons.inj h).1)
  exact HysteresisProg.card_state_ge_of_distinguishable hdist heq

/-- **No fixed finite capacity suffices:** for every `C : ℕ`, depth `n = C` breaks every
finite-state realization with `|τ| ≤ C`. -/
theorem fixed_dim_capacity_fails (C : ℕ) {θ_lo θ_hi : ℝ} (hlt : θ_lo < θ_hi) :
    ∃ n : ℕ, ∀ (τ : Type*) [Fintype τ], Fintype.card τ ≤ C →
      ∀ (b₀ : Fin n → Bool) (Q : HysteresisProg τ (Fin n → ℝ) (Fin n → Bool)),
        ¬ (∀ xs, Q.run xs = (bankProg θ_lo θ_hi n b₀).run xs) := by
  refine ⟨C, fun τ _ hle b₀ Q heq => ?_⟩
  have hlb := bankProg_state_lower_bound hlt C b₀ Q heq
  have hlt_pow : C < 2 ^ C := Nat.lt_two_pow_self
  omega

/-- Direct compression into fewer than `2^n` states merges distinct configurations. -/
theorem fixed_dim_direct_map_merges {τ : Type*} [Fintype τ] {n : ℕ}
    (hcap : Fintype.card τ < 2 ^ n) (f : (Fin n → Bool) → τ) :
    ∃ x y : Fin n → Bool, x ≠ y ∧ f x = f y :=
  Fintype.exists_ne_map_eq_of_card_lt f (by simpa using hcap)

/-! ## Section 2: Closed Holds (0 Ticks) vs. Open Cycles (2 Ticks, Heat) -/

def isSwitchDrive (θ_lo θ_hi u : ℝ) : Bool := decide (θ_hi ≤ u ∨ u ≤ θ_lo)
def AllHold (θ_lo θ_hi : ℝ) (xs : List ℝ) : Prop := ∀ u ∈ xs, θ_lo < u ∧ u < θ_hi
def regTicks (θ_lo θ_hi : ℝ) (xs : List ℝ) : ℕ := (xs.filter (isSwitchDrive θ_lo θ_hi)).length

theorem regTicks_append (θ_lo θ_hi : ℝ) (xs ys : List ℝ) :
    regTicks θ_lo θ_hi (xs ++ ys) = regTicks θ_lo θ_hi xs + regTicks θ_lo θ_hi ys := by
  simp [regTicks, List.filter_append]

private theorem latchProg_runFrom_allHold {θ_lo θ_hi : ℝ} {xs : List ℝ}
    (hhold : AllHold θ_lo θ_hi xs) (b₀ b : Bool) :
    (latchProg θ_lo θ_hi b₀).runFrom b xs = (b, List.replicate xs.length b) := by
  induction xs with
  | nil => rfl
  | cons u us ih =>
    have ⟨hlo, hhi⟩ := hhold u (List.mem_cons_self ..)
    have hus : AllHold θ_lo θ_hi us := fun v hv => hhold v (List.mem_cons_of_mem u hv)
    have hstep : (latchProg θ_lo θ_hi b₀).step b u = (b, b) := by
      simp [latchProg, latchStep_hold_eq_id hlo hhi b]
    rw [HysteresisProg.runFrom_cons, hstep, ih hus]
    rfl

private theorem regTicks_eq_zero_of_allHold {θ_lo θ_hi : ℝ} {xs : List ℝ}
    (hhold : AllHold θ_lo θ_hi xs) : regTicks θ_lo θ_hi xs = 0 := by
  unfold regTicks
  rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
  intro u hu
  have ⟨hlo, hhi⟩ := hhold u hu
  simp [isSwitchDrive, not_le_of_gt hlo, not_le_of_gt hhi]

/-- Deadband holds preserve state and register `0` ticks regardless of history length. -/
theorem closed_hold_zero_ticks_preserves_state {θ_lo θ_hi : ℝ} {xs : List ℝ}
    (hhold : AllHold θ_lo θ_hi xs) (b₀ : Bool) :
    (latchProg θ_lo θ_hi b₀).stateAfter xs = b₀ ∧
    (latchProg θ_lo θ_hi b₀).run xs = List.replicate xs.length b₀ ∧
    regTicks θ_lo θ_hi xs = 0 := by
  have hrun := latchProg_runFrom_allHold hhold b₀ b₀
  exact ⟨by change ((latchProg θ_lo θ_hi b₀).runFrom b₀ xs).1 = b₀; rw [hrun],
         by change ((latchProg θ_lo θ_hi b₀).runFrom b₀ xs).2 = List.replicate xs.length b₀; rw [hrun],
         regTicks_eq_zero_of_allHold hhold⟩

/-- **A switch pays for the uncertainty that it overwrites**: at least `k_B T` times the entropy of the latch before the switch. If
the drive can read the latch, only the entropy that its reading leaves counts (`SecondLaw.overwrite_heat_floor`). -/
theorem switch_heat_ge_overwritten {bath : ThermalBath} (b : Bool) (proc : ThermodynamicProcess (Fin 1 → Bool) bath)
    (hfinal : proc.final = ProbDist.pointMass (fun _ => b)) : bath.kT * shannonEntropy proc.initial ≤ proc.heat := by
  have h := proc.second_law
  rwa [hfinal, shannonEntropy_pointMass, sub_zero] at h

/-- An open high/hold/low/hold cycle records `2` ticks and visits both states. When neither switch can predict the bit that it
overwrites (`uniformBits 1`), the two pay at least `2 k_B T ln 2`. For the general floor see `switch_heat_ge_overwritten`. -/
theorem open_hysteresis_cycle_ticks_and_heat
    {θ_lo θ_hi u_lo u_hi : ℝ} (hlt : θ_lo < θ_hi)
    (hhi : θ_hi ≤ u_hi) (hlo : u_lo ≤ θ_lo)
    {hold₁ hold₂ : List ℝ}
    (hH₁ : AllHold θ_lo θ_hi hold₁) (hH₂ : AllHold θ_lo θ_hi hold₂) (b₀ : Bool)
    {bath : ThermalBath}
    (setProc resetProc : ThermodynamicProcess (Fin 1 → Bool) bath)
    (hset_init : setProc.initial = uniformBits 1)
    (hset_final : setProc.final = ProbDist.pointMass (fun _ => true))
    (hreset_init : resetProc.initial = uniformBits 1)
    (hreset_final : resetProc.final = ProbDist.pointMass (fun _ => false)) :
    let xs := [u_hi] ++ hold₁ ++ [u_lo] ++ hold₂
    regTicks θ_lo θ_hi xs = 2 ∧
    (latchProg θ_lo θ_hi b₀).stateAfter ([u_hi] ++ hold₁) = true ∧
    (latchProg θ_lo θ_hi b₀).stateAfter xs = false ∧
    2 * (bath.kT * Real.log 2) ≤ setProc.heat + resetProc.heat := by
  have hticks : regTicks θ_lo θ_hi ([u_hi] ++ hold₁ ++ [u_lo] ++ hold₂) = 2 := by
    simp only [regTicks_append, regTicks_eq_zero_of_allHold hH₁, regTicks_eq_zero_of_allHold hH₂]
    simp [regTicks, isSwitchDrive, hhi, hlo]
  have hAfterSet : (latchProg θ_lo θ_hi b₀).stateAfter ([u_hi] ++ hold₁) = true := by
    rw [HysteresisProg.stateAfter_append]
    have hs1 : (latchProg θ_lo θ_hi b₀).stateAfter [u_hi] = true := by
      simp [HysteresisProg.stateAfter, HysteresisProg.runFrom, latchProg, latchStep, hhi]
    rw [hs1]
    exact congrArg Prod.fst (latchProg_runFrom_allHold hH₁ b₀ true)
  have hAfterReset :
      (latchProg θ_lo θ_hi b₀).stateAfter ([u_hi] ++ hold₁ ++ [u_lo] ++ hold₂) = false := by
    rw [HysteresisProg.stateAfter_append, HysteresisProg.stateAfter_append, hAfterSet]
    have hnot_hi : ¬ θ_hi ≤ u_lo := not_le_of_gt (hlo.trans_lt hlt)
    have hs2 : ((latchProg θ_lo θ_hi b₀).runFrom true [u_lo]).1 = false := by
      simp [HysteresisProg.runFrom, latchProg, latchStep, hnot_hi, hlo]
    rw [hs2]
    exact congrArg Prod.fst (latchProg_runFrom_allHold hH₂ b₀ false)
  have h1 := landauer_m_bit_erasure 1 (fun _ => true) setProc hset_init hset_final
  have h2 := landauer_m_bit_erasure 1 (fun _ => false) resetProc hreset_init hreset_final
  exact ⟨hticks, hAfterSet, hAfterReset, by push_cast at h1 h2; linarith⟩

/-! ## Section 3: Entangled Anchor–Substrate Machines -/

structure EntangledAnchorMachine (A W Drive : Type*) where
  subStep : A → (W ≃ W)
  obs : W → Drive
  anchorStep : A → Drive → A

namespace EntangledAnchorMachine

variable {A W Drive : Type*}

def jointStep (M : EntangledAnchorMachine A W Drive) : A × W → A × W
  | (a, w) => let w' := M.subStep a w; (M.anchorStep a (M.obs w'), w')

def stateAt (M : EntangledAnchorMachine A W Drive) (s : A × W) (t : ℕ) : A × W :=
  M.jointStep^[t] s

def anchorAt (M : EntangledAnchorMachine A W Drive) (s : A × W) (t : ℕ) : A := (M.stateAt s t).1
def substrateAt (M : EntangledAnchorMachine A W Drive) (s : A × W) (t : ℕ) : W := (M.stateAt s t).2

@[simp] theorem stateAt_zero (M : EntangledAnchorMachine A W Drive) (s : A × W) :
    M.stateAt s 0 = s := rfl

theorem stateAt_succ (M : EntangledAnchorMachine A W Drive) (s : A × W) (t : ℕ) :
    M.stateAt s (t + 1) = M.jointStep (M.stateAt s t) :=
  Function.iterate_succ_apply' M.jointStep t s

def isTick (M : EntangledAnchorMachine A W Drive) [DecidableEq A] (s : A × W) : Bool :=
  decide ((M.jointStep s).1 ≠ s.1)

def tickCount (M : EntangledAnchorMachine A W Drive) [DecidableEq A] (s : A × W) : ℕ → ℕ
  | 0 => 0
  | t + 1 => M.tickCount s t + if M.isTick (M.stateAt s t) then 1 else 0

@[simp] theorem tickCount_zero (M : EntangledAnchorMachine A W Drive) [DecidableEq A] (s : A × W) :
    M.tickCount s 0 = 0 := rfl

theorem tickCount_succ (M : EntangledAnchorMachine A W Drive) [DecidableEq A] (s : A × W) (t : ℕ) :
    M.tickCount s (t + 1) = M.tickCount s t + if M.isTick (M.stateAt s t) then 1 else 0 := rfl

theorem silent_subroutine_eq_iterate (M : EntangledAnchorMachine A W Drive) [DecidableEq A]
    (a : A) (w : W) (k : ℕ)
    (hhold : ∀ j < k, M.anchorStep a (M.obs ((M.subStep a)^[j + 1] w)) = a) :
    M.stateAt (a, w) k = (a, (M.subStep a)^[k] w) ∧
    M.tickCount (a, w) k = 0 ∧
    Function.Bijective ((M.subStep a)^[k]) := by
  have hmain : ∀ m ≤ k,
      M.stateAt (a, w) m = (a, (M.subStep a)^[m] w) ∧ M.tickCount (a, w) m = 0 := by
    intro m hm
    induction m with
    | zero => exact ⟨rfl, rfl⟩
    | succ m ih =>
      have ⟨hstate, hticks⟩ := ih (Nat.le_of_succ_le hm)
      have hstep_a : M.anchorStep a (M.obs (M.subStep a ((M.subStep a)^[m] w))) = a := by
        have h := hhold m (Nat.lt_of_succ_le hm)
        rwa [Function.iterate_succ_apply'] at h
      have hnext : M.stateAt (a, w) (m + 1) = (a, (M.subStep a)^[m + 1] w) := by
        rw [stateAt_succ, hstate]
        simp only [jointStep, hstep_a, Function.iterate_succ_apply']
      have hnotick : M.isTick (M.stateAt (a, w) m) = false := by
        rw [hstate]; simp [isTick, jointStep, hstep_a]
      exact ⟨hnext, by simp [tickCount_succ, hticks, hnotick]⟩
  have ⟨hs, ht⟩ := hmain k le_rfl
  exact ⟨hs, ht, (M.subStep a).bijective.iterate k⟩

theorem anchor_not_autonomous (M : EntangledAnchorMachine A W Drive)
    {a : A} {w₁ w₂ : W}
    (hne : (M.jointStep (a, w₁)).1 ≠ (M.jointStep (a, w₂)).1) :
    ¬ ∃ F : A → A, ∀ w : W, (M.jointStep (a, w)).1 = F a := by
  rintro ⟨F, hF⟩; exact hne ((hF w₁).trans (hF w₂).symm)

theorem substrate_not_autonomous (M : EntangledAnchorMachine A W Drive)
    {a₁ a₂ : A} {w : W}
    (hne : M.subStep a₁ w ≠ M.subStep a₂ w) :
    ¬ ∃ G : W → W, ∀ a : A, (M.jointStep (a, w)).2 = G w := by
  rintro ⟨G, hG⟩; exact hne ((hG a₁).trans (hG a₂).symm)

end EntangledAnchorMachine

def finSuccEquiv (m : ℕ) [NeZero m] : Fin m ≃ Fin m := Equiv.addRight (1 : Fin m)

private theorem finSuccEquiv_mk (k n : ℕ) (hn : n + 1 < k + 3) :
    finSuccEquiv (k + 3) ⟨n, by omega⟩ = ⟨n + 1, hn⟩ := by
  apply Fin.ext
  simp only [finSuccEquiv, Equiv.coe_addRight, Fin.val_add, Fin.val_one']
  rw [Nat.mod_eq_of_lt (by omega : 1 < k + 3), Nat.mod_eq_of_lt hn]

private theorem finSuccEquiv_iterate_zero (k t : ℕ) (ht : t ≤ k + 2) :
    (finSuccEquiv (k + 3))^[t] (0 : Fin (k + 3)) = ⟨t, by omega⟩ := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [Function.iterate_succ_apply', ih (Nat.le_of_succ_le ht)]
    exact finSuccEquiv_mk k t (by omega)

def programmableDelayMachine (k : ℕ) :
    EntangledAnchorMachine Bool (Fin (k + 3)) (Fin (k + 3)) where
  subStep b := if b then (finSuccEquiv (k + 3)).symm else finSuccEquiv (k + 3)
  obs w := w
  anchorStep a w := if w.val = k + 1 then !a else a

/-- Programmable metatime decoupling: `k` silent reversible steps (`tickCount = 0`), anchor tick
at `k + 1` (`tickCount = 1`), then strictly reversed upstream bijection (`subStep true ≠ subStep false`). -/
theorem programmable_metatime_decoupling (k : ℕ) :
    let M := programmableDelayMachine k
    (∀ t ≤ k, M.anchorAt (false, 0) t = false ∧ M.tickCount (false, 0) t = 0) ∧
    M.anchorAt (false, 0) (k + 1) = true ∧
    M.tickCount (false, 0) (k + 1) = 1 ∧
    M.substrateAt (false, 0) (k + 2) = ⟨k, by omega⟩ ∧
    M.subStep true ≠ M.subStep false := by
  let M := programmableDelayMachine k
  have hsilent : ∀ t (ht : t ≤ k), M.stateAt (false, 0) t = (false, ⟨t, by omega⟩) ∧
      M.tickCount (false, 0) t = 0 := by
    intro t ht
    have hsub := M.silent_subroutine_eq_iterate false 0 t (by
      intro j hj
      have hj_eq : (M.subStep false)^[j + 1] (0 : Fin (k + 3)) = ⟨j + 1, by omega⟩ := by
        simpa [M, programmableDelayMachine] using finSuccEquiv_iterate_zero k (j + 1) (by omega)
      rw [hj_eq]
      have hne : j ≠ k := by omega
      simp [M, programmableDelayMachine, hne])
    have ht_eq : (M.subStep false)^[t] (0 : Fin (k + 3)) = ⟨t, by omega⟩ := by
      simpa [M, programmableDelayMachine] using finSuccEquiv_iterate_zero k t (by omega)
    exact ⟨by simpa [ht_eq] using hsub.1, hsub.2.1⟩
  have hk_state : M.stateAt (false, 0) k = (false, ⟨k, by omega⟩) := (hsilent k le_rfl).1
  have hk_ticks : M.tickCount (false, 0) k = 0 := (hsilent k le_rfl).2
  have hstep_k : M.subStep false ⟨k, by omega⟩ = ⟨k + 1, by omega⟩ := by
    change finSuccEquiv (k + 3) ⟨k, by omega⟩ = ⟨k + 1, by omega⟩
    exact finSuccEquiv_mk k k (by omega)
  have hk1_state : M.stateAt (false, 0) (k + 1) = (true, ⟨k + 1, by omega⟩) := by
    rw [EntangledAnchorMachine.stateAt_succ, hk_state]
    simp only [EntangledAnchorMachine.jointStep, hstep_k]
    simp [M, programmableDelayMachine]
  have hk1_tick : M.isTick (M.stateAt (false, 0) k) = true := by
    rw [hk_state]
    simp only [EntangledAnchorMachine.isTick, EntangledAnchorMachine.jointStep, hstep_k]
    simp [M, programmableDelayMachine]
  have hk1_ticks : M.tickCount (false, 0) (k + 1) = 1 := by
    rw [EntangledAnchorMachine.tickCount_succ, hk_ticks, hk1_tick]; simp
  have hstep_rev : M.subStep true ⟨k + 1, by omega⟩ = ⟨k, by omega⟩ := by
    apply (finSuccEquiv (k + 3)).injective
    simp only [M, programmableDelayMachine, ↓reduceIte, Equiv.apply_symm_apply]
    exact (finSuccEquiv_mk k k (by omega)).symm
  have hk2_sub : M.substrateAt (false, 0) (k + 2) = ⟨k, by omega⟩ := by
    unfold EntangledAnchorMachine.substrateAt
    rw [EntangledAnchorMachine.stateAt_succ, hk1_state]
    simp [EntangledAnchorMachine.jointStep, hstep_rev]
  have hsub_ne : M.subStep true ≠ M.subStep false := by
    intro heq
    have hval := congrArg (fun e : Fin (k + 3) ≃ Fin (k + 3) => (e ⟨k + 1, by omega⟩).val) heq
    have hf_eq : M.subStep false ⟨k + 1, by omega⟩ = ⟨k + 2, by omega⟩ := by
      change finSuccEquiv (k + 3) ⟨k + 1, by omega⟩ = ⟨k + 2, by omega⟩
      exact finSuccEquiv_mk k (k + 1) (by omega)
    rw [hstep_rev, hf_eq] at hval
    dsimp only at hval
    omega
  exact ⟨fun t ht => ⟨congrArg Prod.fst (hsilent t ht).1, (hsilent t ht).2⟩,
    congrArg Prod.fst hk1_state, hk1_ticks, hk2_sub, hsub_ne⟩

def hysteresisEntangledMachine {W : Type*} (θ_lo θ_hi : ℝ)
    (U₀ U₁ : W ≃ W) (obs : W → ℝ) : EntangledAnchorMachine Bool W ℝ where
  subStep b := if b then U₁ else U₀
  obs := obs
  anchorStep a u := latchStep θ_lo θ_hi u a

theorem hysteresis_reprograms_upstream {W : Type*} {θ_lo θ_hi : ℝ}
    {U₀ U₁ : W ≃ W} {obs : W → ℝ} {w : W} (hdiff : U₀ w ≠ U₁ w) :
    let M := hysteresisEntangledMachine θ_lo θ_hi U₀ U₁ obs
    ((θ_lo < obs (U₀ w) ∧ obs (U₀ w) < θ_hi) →
      (θ_lo < obs (U₁ w) ∧ obs (U₁ w) < θ_hi) →
      M.jointStep (false, w) = (false, U₀ w) ∧
      M.jointStep (true, w) = (true, U₁ w) ∧
      M.substrateAt (false, w) 1 ≠ M.substrateAt (true, w) 1) ∧
    (θ_hi ≤ obs (U₀ w) →
      M.anchorAt (false, w) 1 = true ∧
      M.substrateAt (false, w) 2 = U₁ (U₀ w)) := by
  let M := hysteresisEntangledMachine θ_lo θ_hi U₀ U₁ obs
  constructor
  · intro h0 h1
    have hs0 := latchStep_hold_eq_id h0.1 h0.2 false
    have hs1 := latchStep_hold_eq_id h1.1 h1.2 true
    refine ⟨by simp [hysteresisEntangledMachine, EntangledAnchorMachine.jointStep, hs0],
            by simp [hysteresisEntangledMachine, EntangledAnchorMachine.jointStep, hs1],
            by simpa [M, hysteresisEntangledMachine, EntangledAnchorMachine.substrateAt,
                EntangledAnchorMachine.stateAt, EntangledAnchorMachine.jointStep] using hdiff⟩
  · intro hhi
    have h1 : M.stateAt (false, w) 1 = (true, U₀ w) := by
      simp [M, hysteresisEntangledMachine, EntangledAnchorMachine.stateAt,
        EntangledAnchorMachine.jointStep, latchStep, hhi]
    refine ⟨congrArg Prod.fst h1, ?_⟩
    unfold EntangledAnchorMachine.substrateAt
    rw [EntangledAnchorMachine.stateAt_succ, h1]
    simp [hysteresisEntangledMachine, EntangledAnchorMachine.jointStep]

theorem bidirectional_entanglement_witness :
    ∃ M : EntangledAnchorMachine Bool Bool Bool,
      (¬ ∃ F : Bool → Bool, ∀ a w : Bool, (M.jointStep (a, w)).1 = F a) ∧
      (¬ ∃ G : Bool → Bool, ∀ a w : Bool, (M.jointStep (a, w)).2 = G w) := by
  let M : EntangledAnchorMachine Bool Bool Bool :=
    { subStep := fun b =>
        if b then
          { toFun := Bool.not, invFun := Bool.not, left_inv := Bool.not_not, right_inv := Bool.not_not }
        else Equiv.refl Bool
      obs := id
      anchorStep := fun a d => xor a d }
  refine ⟨M, ?_, ?_⟩
  · rintro ⟨F, hF⟩
    exact M.anchor_not_autonomous (a := false) (w₁ := false) (w₂ := true)
      (by simp [M, EntangledAnchorMachine.jointStep]) ⟨F, fun w => hF false w⟩
  · rintro ⟨G, hG⟩
    exact M.substrate_not_autonomous (a₁ := false) (a₂ := true) (w := false)
      (by simp [M]) ⟨G, fun a => hG a false⟩

/-! ## Section 4: Tick-Triggered Tape Dilation (`InjectiveWhole` + Arrow) -/

abbrev DilatedState (A W : Type*) := List (ℕ × A) × ℕ × A × W

def dilatedProj {A W : Type*} : DilatedState A W → A × W
  | (_, _, a, w) => (a, w)

def tickDilatedStep {A W Drive : Type*} [DecidableEq A]
    (M : EntangledAnchorMachine A W Drive) : DilatedState A W → DilatedState A W
  | (tape, silent, a, w) =>
    let w' := M.subStep a w
    let a' := M.anchorStep a (M.obs w')
    if a' = a then (tape, silent + 1, a, w') else ((silent, a) :: tape, 0, a', w')

theorem tickDilatedStep_injective {A W Drive : Type*} [DecidableEq A]
    (M : EntangledAnchorMachine A W Drive) :
    Function.Injective (tickDilatedStep M) := by
  rintro ⟨t₁, c₁, a₁, w₁⟩ ⟨t₂, c₂, a₂, w₂⟩ heq
  simp only [tickDilatedStep] at heq
  by_cases h₁ : M.anchorStep a₁ (M.obs (M.subStep a₁ w₁)) = a₁ <;>
    by_cases h₂ : M.anchorStep a₂ (M.obs (M.subStep a₂ w₂)) = a₂
  · simp only [h₁, h₂, ↓reduceIte, Prod.mk.injEq] at heq
    rcases heq with ⟨rfl, hc, rfl, hw⟩
    have hc' : c₁ = c₂ := Nat.succ.inj hc
    subst hc'
    exact Prod.ext rfl (Prod.ext rfl (Prod.ext rfl ((M.subStep a₁).injective hw)))
  · simp only [h₁, h₂, ↓reduceIte, Prod.mk.injEq] at heq; omega
  · simp only [h₁, h₂, ↓reduceIte, Prod.mk.injEq] at heq; omega
  · simp only [h₁, h₂, ↓reduceIte, Prod.mk.injEq, List.cons.injEq] at heq
    rcases heq with ⟨⟨⟨rfl, rfl⟩, rfl⟩, _, _, hw⟩
    exact Prod.ext rfl (Prod.ext rfl (Prod.ext rfl ((M.subStep a₁).injective hw)))

def tickDilatedWhole {A W Drive : Type*} [DecidableEq A]
    (M : EntangledAnchorMachine A W Drive) : InjectiveWhole (DilatedState A W) where
  T := tickDilatedStep M
  injective := tickDilatedStep_injective M

theorem tickDilatedWhole_hasIntrinsicForwardArrow {A W Drive : Type*}
    [DecidableEq A] [Nonempty A] [Nonempty W]
    (M : EntangledAnchorMachine A W Drive) :
    (tickDilatedWhole M).HasIntrinsicForwardArrow := by
  obtain ⟨a₀⟩ := ‹Nonempty A›
  obtain ⟨w₀⟩ := ‹Nonempty W›
  intro hsurj
  obtain ⟨⟨t, c, a, w⟩, heq⟩ := hsurj ([], 0, a₀, w₀)
  change tickDilatedStep M (t, c, a, w) = ([], 0, a₀, w₀) at heq
  simp only [tickDilatedStep] at heq
  by_cases h : M.anchorStep a (M.obs (M.subStep a w)) = a
  · simp only [h, ↓reduceIte, Prod.mk.injEq] at heq; omega
  · simp only [h, ↓reduceIte, Prod.mk.injEq] at heq; exact List.cons_ne_nil _ _ heq.1

theorem dilatedProj_tickDilatedStep {A W Drive : Type*} [DecidableEq A]
    (M : EntangledAnchorMachine A W Drive) (s : DilatedState A W) :
    dilatedProj (tickDilatedStep M s) = M.jointStep (dilatedProj s) := by
  rcases s with ⟨tape, silent, a, w⟩
  simp only [tickDilatedStep, dilatedProj, EntangledAnchorMachine.jointStep]
  by_cases h : M.anchorStep a (M.obs (M.subStep a w)) = a <;> simp [h]

theorem tickDilated_projects_to_jointStep {A W Drive : Type*} [DecidableEq A]
    (M : EntangledAnchorMachine A W Drive) (s : DilatedState A W) (t : ℕ) :
    dilatedProj ((tickDilatedStep M)^[t] s) = M.stateAt (dilatedProj s) t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [Function.iterate_succ_apply', dilatedProj_tickDilatedStep, ih,
      EntangledAnchorMachine.stateAt_succ]

private theorem tickDilated_tape_length_aux {A W Drive : Type*} [DecidableEq A]
    (M : EntangledAnchorMachine A W Drive) (tape : List (ℕ × A)) (c : ℕ) (a : A) (w : W) (t : ℕ) :
    ((tickDilatedStep M)^[t] (tape, c, a, w)).1.length = tape.length + M.tickCount (a, w) t := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [Function.iterate_succ_apply', EntangledAnchorMachine.tickCount_succ]
    have hproj := tickDilated_projects_to_jointStep M (tape, c, a, w) t
    change dilatedProj ((tickDilatedStep M)^[t] (tape, c, a, w)) = M.stateAt (a, w) t at hproj
    rcases hs : (tickDilatedStep M)^[t] (tape, c, a, w) with ⟨tape', c', a', w'⟩
    rw [hs] at ih hproj
    simp only [dilatedProj] at hproj
    simp only [tickDilatedStep]
    by_cases h : M.anchorStep a' (M.obs (M.subStep a' w')) = a'
    · have hnt : M.isTick (M.stateAt (a, w) t) = false := by
        rw [← hproj]; simp [EntangledAnchorMachine.isTick, EntangledAnchorMachine.jointStep, h]
      simp [h, hnt, ih]
    · have ht : M.isTick (M.stateAt (a, w) t) = true := by
        rw [← hproj]; simp [EntangledAnchorMachine.isTick, EntangledAnchorMachine.jointStep, h]
      simp [h, ht, ih, Nat.add_assoc]

theorem tickDilated_tape_length_eq_tickCount {A W Drive : Type*} [DecidableEq A]
    (M : EntangledAnchorMachine A W Drive) (a : A) (w : W) (t : ℕ) :
    ((tickDilatedStep M)^[t] ([], 0, a, w)).1.length = M.tickCount (a, w) t := by
  simpa using tickDilated_tape_length_aux M [] 0 a w t

end

end DimensionalUnification.S4
