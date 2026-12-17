import Unification.ArrayCopy
import Unification.LockClosure
import Mathlib.Data.Fintype.Powerset

/-!
# Reading and steering a reversible array

A reading determines the next kick table. Distinct kinds can give the same kick.
Counting histories of those kicks and counting histories of kinds answer different
questions. The reading itself adds no independent storage to the final array.
-/

namespace Unification.ArraySteer

open ArrayExchange ArrayCopy Coherence CodeOrigin CodesFromCollisions Landauer Fintype LockClosure

variable {Cell K Code : Type*} {N T : ℕ}

/-- The read ports, reader and record-dependent kick table are supplied. -/
structure SteeredLaw (Cell K Code : Type*) (N : ℕ) where
  micro : Equiv.Perm (Fin N → Cell)
  port : Fin N
  init : Fin N → Cell
  kick : Code → K → Equiv.Perm Cell
  P : Set (Fin N)
  read : (P → Cell) → Code

namespace SteeredLaw

variable (L : SteeredLaw Cell K Code N)

/-- Restrict the current array to the read ports. -/
def record (x : Fin N → Cell) : Code := L.read fun i => x i.val

/-- Fixing the record gives an ordinary reversible arrival law. -/
def atRecord (w : Code) : ArrayLaw Cell K N := ⟨L.micro, L.port, L.kick w, L.init⟩

/-- Each specified record and kind acts by a permutation. -/
def arrive (w : Code) (k : K) : Equiv.Perm (Fin N → Cell) := (L.atRecord w).arrive k

/-- The tail acts first. The index counts arrivals and the new array supplies the reading. -/
def run : (t : ℕ) → History K t → (Fin N → Cell) × Code
  | 0, _ => (L.init, L.record L.init)
  | t + 1, h =>
    let prev := run t (Fin.tail h)
    let x := L.arrive prev.2 (h 0) prev.1
    (x, L.record x)

/-- The record contains no information beyond the array at any arrival count. -/
theorem run_record (h : History K T) : (L.run T h).2 = L.record (L.run T h).1 := by
  cases T <;> rfl

/-- The abstract code update sees only the old array. Carry the reader as the code
and evaluate it on the current array. A constant reader implements replay. -/
def loop : FeedbackLoop Unit (Fin N → Cell) K ((Fin N → Cell) → Code) where
  wholeStep reader k s := ((), L.arrive (reader s.2) k s.2)
  codeStep _ _ := L.record

/-- Exact correspondence before evaluation. The shadow is constant and the reader
at the end of the closed run is the live reader. -/
theorem closedRun_eq (h : History K T) :
    L.loop.closedRun ((), L.init) L.record T h = (((), (L.run T h).1), L.record) := by
  induction T with
  | zero => rfl
  | succ t ih =>
    rw [FeedbackLoop.closedRun, ih (Fin.tail h), run]
    simp only [L.run_record]
    rfl

/-- Evaluating the final reader returns the entire steered result. -/
theorem closedRun_read (h : History K T) :
    let r := L.loop.closedRun ((), L.init) L.record T h
    (r.1.2, r.2 r.1.2) = L.run T h := by
  rw [closedRun_eq]
  exact Prod.ext rfl (L.run_record h).symm

/-- At raw overflow even live feedback merges histories. -/
theorem live_collision [Fintype Cell] [Fintype K]
    (large : card (Fin N → Cell) < card K ^ T) : ¬ Function.Injective (L.run T) := by
  intro hinj
  apply large.not_ge
  have inj : Function.Injective (fun h => (L.run T h).1) := by
    intro h g heq
    apply hinj
    exact Prod.ext heq ((L.run_record h).trans ((congrArg L.record heq).trans
      (L.run_record g).symm))
  simpa [card_fun] using card_le_of_injective _ inj

/-- Any sequence of records fixed independently of the history fails at raw overflow. -/
theorem replay_collision [Fintype Cell] [Fintype K]
    (large : card (Fin N → Cell) < card K ^ T) (w : ℕ → Code) :
    ¬ Function.Injective (L.loop.replayRun (fun n _ => w n) ((), L.init) T) := by
  let _ : Nonempty (Fin N → Cell) := ⟨L.init⟩
  exact L.loop.replayRun_not_injective (a := ()) (fun _ _ _ => rfl) large _ _

/-- Distinct permutations under one fixed reading. -/
noncomputable def kicks [Fintype K] (w : Code) : Finset (Equiv.Perm Cell) := by
  classical
  exact Finset.univ.image (L.kick w)

/-- Size of the effective alphabet. -/
noncomputable def kickCount [Fintype K] (w : Code) : ℕ := (L.kicks w).card

/-- Taking the image of the kick table cannot increase the alphabet size. -/
theorem kickCount_le [Fintype K] (w : Code) : L.kickCount w ≤ card K := by
  classical
  unfold kickCount kicks
  exact Finset.card_image_le.trans_eq Finset.card_univ

/-- Run the same array directly on distinct kicks available at w. -/
noncomputable def effectiveLaw [Fintype K] (w : Code) : ArrayLaw Cell (L.kicks w) N :=
  ⟨L.micro, L.port, fun k => k.val, L.init⟩

/-- At the effective overflow count two different kick histories share an array.
With zero or one available kick the power never exceeds the nonempty capacity. -/
theorem effective_collision [Fintype Cell] [Fintype K] (w : Code)
    (hk : 1 < L.kickCount w)
    (late : overflowStep (L.kickCount w) (card (Fin N → Cell)) ≤ T) :
    ¬ Function.Injective ((L.effectiveLaw w).run (t := T)) := by
  rw [card_fun, card_fin] at late
  have large := (ArrayOrigin.overflow_step_iff hk
    (card_pos_iff.mpr ⟨L.init L.port⟩)).mp late
  apply run_collides_at_overflow
  simpa only [Fintype.card_coe, kickCount] using large

/-- Both indices are arrival counts. Compare raw kinds with distinct kicks at fixed
`w`, assuming at least two kicks. This also covers equal alphabet sizes. Strict
delay means that kick histories still fit at the first raw overflow count. -/
theorem steering_delay [Fintype Cell] [Fintype K] (w : Code) (hk : 1 < L.kickCount w) :
    let capacity := card (Fin N → Cell)
    let raw := overflowStep (card K) capacity
    let effective := overflowStep (L.kickCount w) capacity
    raw ≤ effective ∧ (raw < effective ↔ L.kickCount w ^ raw ≤ capacity) := by
  have hp : 0 < card (Fin N → Cell) := card_pos_iff.mpr ⟨L.init⟩
  have hle := L.kickCount_le w
  dsimp only [overflowStep]
  constructor
  · apply Nat.succ_le_succ
    exact (Nat.le_log_iff_pow_le hk hp.ne').2
      ((Nat.pow_le_pow_left hle _).trans (Nat.pow_log_le_self _ hp.ne'))
  · exact Nat.lt_succ_iff.trans (Nat.le_log_iff_pow_le hk hp.ne')

end SteeredLaw

/-- Two rotating bits. Port one reads the last kicked bit after rotation.
A false reading singles out kind two and a true reading singles out kind one. -/
def wheel : SteeredLaw Bool (Fin 3) Bool 2 where
  micro := rotate Bool 2
  port := 0
  init := fun _ => false
  kick w k := bitKick (decide (k = if w then 1 else 2))
  P := {1}
  read x := x ⟨1, rfl⟩

/-- At the initial reading kinds zero and one coincide. Exactly two kicks remain. -/
theorem wheel_kicks :
    wheel.kick false 0 = wheel.kick false 1 ∧ wheel.kickCount false = 2 := by
  classical
  refine ⟨rfl, ?_⟩
  have img : wheel.kicks false = {bitKick false, bitKick true} := by
    ext p
    simp only [SteeredLaw.kicks, Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton]
    constructor
    · rintro ⟨k, rfl⟩
      fin_cases k
      · exact Or.inl rfl
      · exact Or.inl rfl
      · exact Or.inr rfl
    · rintro (rfl | rfl)
      · exact ⟨0, rfl⟩
      · exact ⟨2, rfl⟩
  have ne : bitKick false ≠ bitKick true := by
    intro h
    have eq := congrArg (fun p : Equiv.Perm Bool => p false) h
    simp [bitKick] at eq
  unfold SteeredLaw.kickCount
  rw [img]
  simp [ne]

/-- Four states overflow at count two for three kinds and count three for two kicks.
Both replay and live reading lose raw histories at count two. -/
theorem wheel_overflow (w : ℕ → Bool) :
    overflowStep (card (Fin 3)) (card (Fin 2 → Bool)) = 2 ∧
    overflowStep (wheel.kickCount false) (card (Fin 2 → Bool)) = 3 ∧
    ¬ Function.Injective (wheel.loop.replayRun (fun n _ => w n) ((), wheel.init) 2) ∧
    ¬ Function.Injective (wheel.run 2) := by
  have large : card (Fin 2 → Bool) < card (Fin 3) ^ 2 := by simp
  rw [wheel_kicks.2, card_fun, card_fin, card_fin, card_bool]
  exact ⟨by decide, by decide, wheel.replay_collision large w, wheel.live_collision large⟩

/-- The two kicks in the image really can store two arrivals in this rotation.
A third binary kick necessarily merges histories. -/
theorem wheel_binary_capacity :
    Function.Bijective ((rotation false bitKick 2).run (t := 2)) ∧
    ¬ Function.Injective ((rotation false bitKick 2).run (t := 3)) :=
  ⟨held_word 2, run_collides_at_overflow _ (by decide)⟩

/-- After kind two, live reading distinguishes zero from one. Replaying the
initial false reading loses this particular distinction. The head is newest. -/
theorem wheel_live_distinction :
    let h : History (Fin 3) 2 := ![0, 2]
    let g : History (Fin 3) 2 := ![1, 2]
    let replay := wheel.loop.replayRun (fun _ _ => false) ((), wheel.init) 2
    wheel.run 2 h ≠ wheel.run 2 g ∧ replay h = replay g := by
  refine ⟨fun eq => ?_, rfl⟩
  have bad : false = true := congrArg Prod.snd eq
  contradiction

/-- The reverse pair. After kind two the live reading makes kinds zero and two act
alike, so the live run merges a pair that replay of the false reading keeps apart.
Neither run keeps every distinction the other keeps. -/
theorem wheel_replay_distinction :
    let h : History (Fin 3) 2 := ![0, 2]
    let g : History (Fin 3) 2 := ![2, 2]
    let replay := wheel.loop.replayRun (fun _ _ => false) ((), wheel.init) 2
    wheel.run 2 h = wheel.run 2 g ∧ replay h ≠ replay g := by
  refine ⟨?_, fun eq => ?_⟩
  · refine Prod.ext (funext fun i => ?_) rfl
    fin_cases i <;> rfl
  · exact absurd (congrFun (congrArg (fun r => r.1.2) eq) 1) (by decide)

variable {bits : ℕ} {bath : ThermalBath} {e : ℝ}

/-- For uniform raw histories assume an encoding process for the actual final
array. The arrival count T exceeds capacity in the sense of the power inequality. -/
theorem overflow_heat_bound [Fintype Cell] [DecidableEq Cell] [Fintype K] [Nonempty K]
    [DecidableEq K] (L : SteeredLaw Cell K Code N)
    (proc : EncodingProcess bath (fun h => (L.run T h).1))
    (large : card (Fin N → Cell) < card K ^ T) :
    let charge := bath.kT * Real.log 2 *
      (T * Real.logb 2 (card K) - Real.logb 2 (card (Fin N → Cell)))
    ¬ Function.Injective (L.run T) ∧ 0 < charge ∧ charge ≤ proc.process.heat :=
  ⟨L.live_collision large, coherence_overflow_heat proc large⟩

/-- Assume a target word, independent errors and a budget parameter σ.
This is the exact feasibility threshold per restoration. -/
theorem restoration_iff (bath : ThermalBath) (σ : ℝ) (he0 : 0 ≤ e) (he1 : e ≤ 1)
    (x : Fin bits → Bool) :
    Maintainable bath σ he0 he1 x ↔
      bath.kT * Real.log 2 * (bits * binEntropyBits e) ≤
        bath.kT * Real.log 2 * Real.logb 2 σ := by
  rw [maintainable_iff, mul_le_mul_iff_right₀ (mul_pos bath.kT_pos (Real.log_pos one_lt_two))]

/-- Compare only lower bounds. The count `restorations` per overflow is assumed.
No conversion of dissipated heat to available work is implied. -/
theorem compare_charges (bath : ThermalBath) (restorations bits T kinds capacity : ℕ) (e : ℝ) :
    restorations * (bath.kT * Real.log 2 * (bits * binEntropyBits e)) ≤
      bath.kT * Real.log 2 * (T * Real.logb 2 kinds - Real.logb 2 capacity) ↔
    restorations * (bits * binEntropyBits e) ≤
      T * Real.logb 2 kinds - Real.logb 2 capacity := by
  rw [mul_left_comm (restorations : ℝ), mul_le_mul_iff_right₀
    (mul_pos bath.kT_pos (Real.log_pos one_lt_two))]

/-- Both monotone maps are assumptions. The array law supplies no allocation
rule from readable ports to offered budget parameters, and affordability alone
does not specify which ports become readable. -/
structure PortPolicy (N : ℕ) where
  select : Set (Fin N) →o Set ℝ
  maintain : Set ℝ →o Set (Fin N)

namespace PortPolicy

variable (S : PortPolicy N)

/-- Closure uses inclusion on both readable ports and budget offers. -/
def system : LockSystem (Set (Fin N)) (Set ℝ) := ⟨S.select, S.maintain⟩

/-- The least closed pair is contained in every closed pair in both coordinates. -/
theorem least (p : S.system.ClosedPair) :
    S.system.leastClosedPair.locks ⊆ p.locks ∧
    S.system.leastClosedPair.molecules ⊆ p.molecules :=
  S.system.leastClosedPair_le p

/-- Round trips from the empty reading increase and reach the least closed reading.
Here k counts round trips, independently of the arrival count. -/
theorem growth (k : ℕ) :
    S.system.roundTrip^[k] ⊥ ≤ S.system.roundTrip^[k + 1] ⊥ ∧
    S.system.roundTrip^[k] ⊥ ≤ S.system.roundTrip.lfp ∧
    ∃ n, n + 1 ≤ card (Set (Fin N)) ∧
      S.system.roundTrip.lfp = S.system.roundTrip^[n] ⊥ :=
  ⟨LockSystem.iterate_bot_mono _ k, LockSystem.iterate_bot_le_lfp _ k,
    S.system.lfp_eq_iterate_bot_of_fintype⟩

/-- Assume empty reading offers nothing and no offer maintains no ports.
Every round trip from below stays empty, excluding every nonempty closed reading. -/
theorem empty_trap (hs : S.select ⊥ = ⊥) (hm : S.maintain ⊥ = ⊥) :
    S.system.roundTrip.lfp = ⊥ ∧ S.system.leastClosedPair.molecules = ⊥ ∧
    ∀ p : S.system.ClosedPair, p.locks.Nonempty → ∀ k : ℕ,
      S.system.roundTrip^[k] ⊥ ≠ p.locks := by
  have fixed : S.system.roundTrip ⊥ = ⊥ := by
    change S.maintain (S.select ⊥) = ⊥
    rw [hs, hm]
  have leastEq : S.system.roundTrip.lfp = ⊥ :=
    LockSystem.lfp_eq_of_iterate_bot_eq S.system.roundTrip (k := 0) fixed.symm
  refine ⟨leastEq, ?_, ?_⟩
  · change S.select S.system.roundTrip.lfp = ⊥
    rw [leastEq, hs]
  · intro p hp k eq
    have h := LockSystem.iterate_bot_le_lfp S.system.roundTrip k
    rw [eq, leastEq] at h
    obtain ⟨i, hi⟩ := hp
    exact h hi

/-- Assume any nonempty reading offers σ for one restoration of the common
target x, and successful restoration enables all ports together. The test for
a sufficient offer is exactly the copy ledger. -/
def ledger (N : ℕ) (bath : ThermalBath) (σ : ℝ) (he0 : 0 ≤ e) (he1 : e ≤ 1)
    (x : Fin bits → Bool) : PortPolicy N where
  select :=
    { toFun := fun P => {b | P.Nonempty ∧ b = σ}
      monotone' := fun _ _ h _ hb => ⟨hb.1.mono h, hb.2⟩ }
  maintain :=
    { toFun := fun B => {_i | ∃ b ∈ B, Maintainable bath b he0 he1 x}
      monotone' := by
        rintro _ _ h _ ⟨b, hb, hx⟩
        exact ⟨b, h hb, hx⟩ }

/-- For the assumed offer rule the least reading is empty even when the full
reading closes. The latter closes exactly at the restoration threshold. -/
theorem ledger_closure [NeZero N] (bath : ThermalBath) (σ : ℝ)
    (he0 : 0 ≤ e) (he1 : e ≤ 1) (x : Fin bits → Bool) :
    let S := ledger N bath σ he0 he1 x
    S.system.roundTrip.lfp = ⊥ ∧
    (S.system.roundTrip ⊤ = ⊤ ↔ bits * binEntropyBits e ≤ Real.logb 2 σ) := by
  let R := ledger N bath σ he0 he1 x
  have hs : R.select ⊥ = ⊥ := by
    ext b
    change ((⊥ : Set (Fin N)).Nonempty ∧ b = σ) ↔ b ∈ (⊥ : Set ℝ)
    simp
  have hm : R.maintain ⊥ = ⊥ := by
    ext i
    change (∃ b ∈ (⊥ : Set ℝ), Maintainable bath b he0 he1 x) ↔ i ∈ (⊥ : Set (Fin N))
    simp
  refine ⟨(R.empty_trap hs hm).1, ?_⟩
  rw [← maintainable_iff bath σ he0 he1 x]
  constructor
  · intro eq
    have mem : (0 : Fin N) ∈ R.system.roundTrip ⊤ := by
      rw [show R.system.roundTrip ⊤ = ⊤ from eq]
      trivial
    change ∃ b, ((⊤ : Set (Fin N)).Nonempty ∧ b = σ) ∧ Maintainable bath b he0 he1 x at mem
    obtain ⟨b, ⟨_, hb⟩, h⟩ := mem
    exact hb ▸ h
  · intro h
    apply top_unique
    intro i hi
    change ∃ b, ((⊤ : Set (Fin N)).Nonempty ∧ b = σ) ∧ Maintainable bath b he0 he1 x
    exact ⟨σ, ⟨⟨i, hi⟩, rfl⟩, h⟩

end PortPolicy

end Unification.ArraySteer
