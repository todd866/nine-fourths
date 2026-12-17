import Unification.CodeOrigin
import Unification.CodeLayerGeometry

/-!
# Histories held between parts and read at ports

An array can hold more histories than any coordinate can distinguish.
At overflow a lossy packing covers the interior. Reading a nonempty set of
ports then retains information, and a sufficiently short binary representation
first pays at that count of perturbations. Capacity does not select the ports.
The packings are chosen separately at each length. No update law is inferred.
-/

namespace Unification.ArrayOrigin

open Coherence CodeOrigin CodesFromCollisions CodeLayerGeometry Landauer Fintype

variable {A Cell K : Type*} {N T : ℕ}

/-- Lossless absorption at a fixed shadow is equivalent to the array capacity bound. -/
theorem array_absorbs_iff [Fintype Cell] [Fintype K] (a : A) :
    (∃ result : History K T → A × (Fin N → Cell),
      (∀ h, (result h).1 = a) ∧ Function.Injective result) ↔ card K ^ T ≤ card Cell ^ N := by
  simpa [card_fun] using (can_absorb_iff (B := Fin N → Cell) (K := K) a T)

/-- Above one part's capacity every coordinate merges histories, even in a lossless packing. -/
theorem between_parts [Fintype Cell] [Fintype K] (large : card Cell < card K ^ T)
    (result : History K T → A × (Fin N → Cell)) (i : Fin N) :
    ¬ Function.Injective (fun h => (result h).2 i) := by
  intro inj
  exact large.not_ge (by simpa [card_fun] using card_le_of_injective _ inj)

variable {k s : ℕ}

/-- Exact integer threshold for positive cell capacity and at least two kinds. -/
theorem overflow_step_iff (hk : 1 < k) (hs : 0 < s) :
    overflowStep k (s ^ N) ≤ T ↔ s ^ N < k ^ T := by
  rw [← not_le (a := k ^ T), ← Nat.le_log_iff_pow_le hk (pow_pos hs N).ne']
  exact Nat.lt_iff_add_one_le.symm.trans not_le.symm

/-- Increasing the number of parts cannot advance overflow. -/
theorem overflow_step_mono (k : ℕ) (hs : 0 < s) :
    Monotone (fun n : ℕ => overflowStep k (s ^ n)) :=
  fun _ _ h => Nat.succ_le_succ (Nat.log_mono_right (Nat.pow_le_pow_right hs h))

/-- Every fixed perturbation count fits in all sufficiently large arrays. -/
theorem overflow_step_unbounded (hk : 1 < k) (hs : 1 < s) (T : ℕ) :
    ∃ n : ℕ, ∀ N ≥ n, T < overflowStep k (s ^ N) := by
  refine ⟨k ^ T, fun N h => ?_⟩
  rw [← not_le, overflow_step_iff hk (by omega), not_lt]
  exact h.trans (Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_left hs N))

/-- For a nonempty array the delay is strict exactly when the old overflow fits. -/
theorem single_part_overflows_first (hk : 1 < k) (hs : 0 < s) (hN : 1 ≤ N) :
    overflowStep k s ≤ overflowStep k (s ^ N) ∧
      (overflowStep k s < overflowStep k (s ^ N) ↔ k ^ overflowStep k s ≤ s ^ N) := by
  constructor
  · simpa using overflow_step_mono k hs hN
  · rw [← not_le, overflow_step_iff hk hs, not_lt]

/-- Restriction to the chosen coordinates. -/
def observe (P : Finset (Fin N)) (x : Fin N → Cell) : P → Cell := fun i => x i

/-- The identity permutation supplies reversible microdynamics for the finite cut. -/
def portRegister (Cell : Type*) [Fintype Cell] (P : Finset (Fin N)) :
    ChemicalRegister (Fin N → Cell) (P → Cell) :=
  ⟨Equiv.refl _, observe P⟩

/-- Every port assignment extends by filling the other coordinates arbitrarily. -/
theorem observe_surjective [Nonempty Cell] (P : Finset (Fin N)) :
    Function.Surjective (observe (Cell := Cell) P) := by
  obtain ⟨c⟩ := ‹Nonempty Cell›
  intro y
  exact ⟨fun i => if h : i ∈ P then y ⟨i,h⟩ else c, by ext i; simp [observe]⟩

/-- Counting identity. The free coordinates of a fibre are exactly the nonports. -/
theorem collision_class_card [Fintype Cell] [DecidableEq Cell] (P : Finset (Fin N))
    (y : P → Cell) :
    (collisionClass (observe P) y).card = card Cell ^ (N - P.card) := by
  let e : ↥(collisionClass (observe P) y) ≃ (↥(Pᶜ) → Cell) :=
    { toFun := fun x i => x.val i
      invFun := fun z => ⟨fun i => if h : i ∈ P then y ⟨i,h⟩
          else z ⟨i, Finset.mem_compl.mpr h⟩, by
        rw [mem_collisionClass]
        ext i
        simp [observe]⟩
      left_inv := by
        intro x
        have hx := (mem_collisionClass _ _ _).mp x.property
        apply Subtype.ext
        funext i
        by_cases hi : i ∈ P
        · simpa [hi, observe] using (congrFun hx ⟨i,hi⟩).symm
        · simp [hi]
      right_inv := by
        intro z
        funext i
        simp [Finset.mem_compl.mp i.property] }
  rw [← card_coe, card_congr e, card_fun, card_coe, Finset.card_compl, card_fin]

/-- Omitting any coordinate merges distinct interiors when a part has two or more states. -/
theorem port_collision [Fintype Cell] [DecidableEq Cell] (hs : 1 < card Cell)
    (P : Finset (Fin N)) (proper : P.card < N) :
    ∃ x y : Fin N → Cell, x ≠ y ∧ observe P x = observe P y := by
  let _ : Nonempty Cell := card_pos_iff.mp (by omega)
  exact (forced_collision_of_collapse (portRegister Cell P)
    (by simpa [card_fun] using Nat.pow_lt_pow_right hs proper)).1

/-- After at least one append (n + 1 observations), keeping the sequence beats keeping
only the last observation. At one observation the two counts coincide. -/
theorem inherited_outgrows [Fintype Cell] [DecidableEq Cell] (hs : 1 < card Cell)
    (P : Finset (Fin N)) (hp : 0 < P.card) (n : ℕ) (hn : 1 ≤ n) :
    (discardedRecords (observe (Cell := Cell) P) n).card <
      (inheritedRecords (observe (Cell := Cell) P) n).card := by
  let _ : Nonempty Cell := card_pos_iff.mp (by omega)
  exact card_discardedRecords_lt_inheritedRecords
    (by rw [card_fun, card_coe]; exact Nat.one_lt_pow hp.ne' hs) (observe_surjective P) hn

section Encoding

variable [Fintype Cell] [Nonempty Cell] [Fintype K] [Nonempty K] [DecidableEq K]

/-- Choose a lossless packing while it fits. Beyond capacity choose a left inverse
of an embedding in the opposite direction, so every interior remains reachable. -/
noncomputable def pack (Cell : Type*) [Fintype Cell] [Nonempty Cell]
    (N : ℕ) (T : ℕ) : History K T → (Fin N → Cell) :=
  if h : card (History K T) ≤ card (Fin N → Cell) then
    (Function.Embedding.nonempty_of_card_le h).some
  else
    Function.invFun (Function.Embedding.nonempty_of_card_le (le_of_not_ge h)).some

omit [Nonempty K] [DecidableEq K] in
/-- Before overflow the chosen packing itself distinguishes all histories. -/
theorem pack_injective (fits : card K ^ T ≤ card Cell ^ N) :
    Function.Injective (pack (K := K) Cell N T) := by
  have h : card (History K T) ≤ card (Fin N → Cell) := by simpa [card_fun] using fits
  rw [pack, dite_eq_left h]
  exact Function.Embedding.injective _

omit [Nonempty K] [DecidableEq K] in
/-- After overflow the chosen packing reaches every array state. -/
theorem pack_surjective (overflow : card Cell ^ N < card K ^ T) :
    Function.Surjective (pack (K := K) Cell N T) := by
  have h : card (Fin N → Cell) < card (History K T) := by simpa [card_fun] using overflow
  rw [pack, dite_eq_right h.not_ge]
  exact Function.invFun_surjective (Function.Embedding.injective _)

/-- A fixed binary spelling distinguishes all assignments to the chosen ports. -/
noncomputable def spelling (Cell : Type*) [Fintype Cell] (P : Finset (Fin N)) {bits : ℕ}
    (room : card Cell ^ P.card ≤ 2 ^ bits) : (P → Cell) ↪ (Fin bits → Bool) :=
  (Function.Embedding.nonempty_of_card_le (by simpa [card_fun] using room)).some

/-- Pack the history, restrict to ports, then write the resulting word in bits. -/
noncomputable def boundaryCode (P : Finset (Fin N)) {bits : ℕ}
    (room : card Cell ^ P.card ≤ 2 ^ bits) (T : ℕ) : History K T → Fin bits → Bool :=
  spelling Cell P room ∘ observe P ∘ pack Cell N T

/-- A bit budget is strictly shorter precisely when its alphabet is smaller. -/
theorem shorter_iff {bits : ℕ} (hk : 1 < k) :
    (bits : ℝ) < (T : ℝ) * Real.logb 2 (k : ℝ) ↔ 2 ^ bits < k ^ T := by
  have pos : 0 < (k : ℝ) := by exact_mod_cast (show 0 < k by omega)
  rw [← Real.logb_pow, Real.lt_logb_iff_rpow_lt (by norm_num) (pow_pos pos T),
    Real.rpow_natCast]
  norm_cast

omit [DecidableEq K] in
/-- With a nonempty boundary and at least two cell states, overflow reaches
two distinct port words with positive probability under uniform histories. -/
theorem boundary_retains (hs : 1 < card Cell) (P : Finset (Fin N)) (hp : 0 < P.card)
    {bits : ℕ} (room : card Cell ^ P.card ≤ 2 ^ bits) (overflow : card Cell ^ N < card K ^ T) :
    0 < shannonEntropy (outputDistribution (boundaryCode (K := K) P room T)) := by
  let f := boundaryCode (K := K) P room T
  have surj := (observe_surjective P).comp (pack_surjective overflow)
  have _ : Nontrivial (P → Cell) := one_lt_card_iff_nontrivial.mp (by
    rw [card_fun, card_coe]
    exact Nat.one_lt_pow hp.ne' hs)
  obtain ⟨x,y,hxy⟩ := exists_pair_ne (P → Cell)
  obtain ⟨u,hu⟩ := surj x
  obtain ⟨v,hv⟩ := surj y
  have diff : f u ≠ f v := fun eq =>
    hxy (hu.symm.trans (((spelling Cell P room).injective eq).trans hv))
  have heq : outputDistribution f = codeWordDist f ProbDist.uniform := by
    ext m
    simp [outputDistribution, codeWordDist, FeedbackBound.sndMarginal,
      FeedbackBound.codeReadoutJoint, FeedbackBound.channelJoint, ProbDist.pointMass,
      ProbDist.uniform, eq_comm]
  change 0 < shannonEntropy (outputDistribution f)
  rw [heq]
  exact (RecordRequiresErasure.nonconstant_initial_record_info_pos ProbDist.uniform
    (by intro h; simp [ProbDist.uniform]; positivity) f ⟨u,v,diff⟩).2.1

/-- The cut supplies the encoding and an ideal run. The bit alphabet must cover the
ports and be smaller than the history space at the first overflow. -/
theorem boundary_first (a : A) (bath : ThermalBath) (hk : 1 < card K) (hs : 1 < card Cell)
    (P : Finset (Fin N)) (hp : 0 < P.card) {bits : ℕ} (room : card Cell ^ P.card ≤ 2 ^ bits)
    (small : 2 ^ bits < card K ^ overflowStep (card K) (card Cell ^ N)) :
    IsLeast {t | CodePays (B := Fin N → Cell) a bath (boundaryCode (K := K) P room t)}
      (overflowStep (card K) (card Cell ^ N)) := by
  have cap : card (Fin N → Cell) = card Cell ^ N := by simp
  rw [← cap] at small ⊢
  have overflow : card Cell ^ N < card K ^ overflowStep (card K) (card (Fin N → Cell)) := by
    rw [cap, ← overflow_step_iff hk (by omega)]
  exact (first_code_at_capacity (B := Fin N → Cell) a bath (boundaryCode P room) hk
    (idealEncodingProcess bath (Classical.arbitrary _) (fun _ => false) _)
    ((shorter_iff hk).2 small) (boundary_retains hs P hp room overflow)).1

end Encoding

/-- Input data for a window where the whole can hold more than one part,
and a binary alphabet for the boundary at overflow. -/
structure ArrayPremises (A Cell K : Type*) [Fintype Cell] [Fintype K] (N : ℕ) where
  shadow : A
  bath : ThermalBath
  states : 1 < card Cell
  kinds : 1 < card K
  length : ℕ
  large : card Cell < card K ^ length
  fits : card K ^ length ≤ card Cell ^ N
  ports : Finset (Fin N)
  visible : 0 < ports.card
  proper : ports.card < N
  bits : ℕ
  room : card Cell ^ ports.card ≤ 2 ^ bits
  small : 2 ^ bits < card K ^ overflowStep (card K) (card Cell ^ N)

/-- Assume finite nontrivial alphabets, a representative and bath, a length exceeding
one part but fitting the array, a nonempty proper cut, and enough bits for its words
but fewer bit strings than histories at overflow. Uniform histories and ideal heat
are those of the encoding model. The selected packing witnesses distributed storage. -/
theorem origin_chain [Fintype Cell] [Nonempty Cell] [DecidableEq Cell]
    [Fintype K] [Nonempty K] [DecidableEq K] (P : ArrayPremises A Cell K N) :
    (∀ t : ℕ, (∃ result : History K t → A × (Fin N → Cell),
      (∀ h, (result h).1 = P.shadow) ∧ Function.Injective result) ↔
        card K ^ t ≤ card Cell ^ N) ∧
    (Function.Injective (pack (K := K) Cell N P.length) ∧
      ∀ i : Fin N, ¬ Function.Injective (fun h : History K P.length => pack Cell N P.length h i)) ∧
    (∃ x y : Fin N → Cell, x ≠ y ∧ observe P.ports x = observe P.ports y) ∧
    IsLeast {t | CodePays (B := Fin N → Cell) P.shadow P.bath
      (boundaryCode (K := K) P.ports P.room t)} (overflowStep (card K) (card Cell ^ N)) ∧
    ∀ n : ℕ, 1 ≤ n →
      (discardedRecords (observe (Cell := Cell) P.ports) n).card <
        (inheritedRecords (observe (Cell := Cell) P.ports) n).card :=
  ⟨fun _ => array_absorbs_iff P.shadow,
    ⟨pack_injective P.fits, between_parts P.large (fun h => (P.shadow, pack Cell N P.length h))⟩,
    port_collision P.states P.ports P.proper,
    boundary_first P.shadow P.bath P.kinds P.states P.ports P.visible P.room P.small,
    inherited_outgrows P.states P.ports P.visible⟩

/-- Four binary parts with any one visible coordinate and a unit bath. -/
noncomputable def onePort (i : Fin 4) : ArrayPremises Unit Bool Bool 4 where
  shadow := ()
  bath := ⟨1, 1, by norm_num, by norm_num⟩
  states := by decide
  kinds := by decide
  length := 4
  large := by decide
  fits := by decide
  ports := {i}
  visible := by simp
  proper := by simp
  bits := 1
  room := by simp
  small := by rw [card_bool, overflowStep, Nat.log_pow (by decide : 1 < 2)]; decide

/-- Two valid singleton boundaries disagree on which interiors they identify. -/
theorem capacity_does_not_pick_the_code :
    ∃ P Q : ArrayPremises Unit Bool Bool 4, P.ports.card = Q.ports.card ∧
      codePartition (observe (Cell := Bool) P.ports) ≠
        codePartition (observe (Cell := Bool) Q.ports) := by
  refine ⟨onePort 0, onePort 1, by simp [onePort], ?_⟩
  let x : Fin 4 → Bool := fun _ => false
  let y : Fin 4 → Bool := fun i => decide (i = 1)
  intro eq
  have same : observe (onePort 0).ports x = observe (onePort 0).ports y := by
    funext i
    have hi : i.val = 0 := Finset.mem_singleton.mp i.property
    simp [observe, x, y, hi]
  have shared := (same_codeClass_iff_collisionKernel (observe (onePort 0).ports) x y).2 same
  rw [eq] at shared
  have diff : observe (onePort 1).ports x = observe (onePort 1).ports y :=
    (same_codeClass_iff_collisionKernel _ x y).1 shared
  simpa [observe, x, y] using congrFun diff ⟨1, Finset.mem_singleton_self _⟩

/-- Sixteen interiors hold four binary perturbations. A one-bit port record
first pays on the fifth perturbation. -/
theorem example_array :
    overflowStep (card Bool) (card Bool ^ 4) = 5 ∧
    Function.Injective (pack (K := Bool) Bool 4 4) ∧
    (∀ i : Fin 4, ¬ Function.Injective (fun h : History Bool 4 => pack Bool 4 4 h i)) ∧
    IsLeast {t | CodePays (B := Fin 4 → Bool) () (onePort 0).bath
      (boundaryCode (K := Bool) (onePort 0).ports (onePort 0).room t)} 5 := by
  have step : overflowStep (card Bool) (card Bool ^ 4) = 5 := by
    rw [card_bool, overflowStep, Nat.log_pow (by decide : 1 < 2)]
  have chain := origin_chain (onePort 0)
  exact ⟨step, chain.2.1.1, chain.2.1.2, step ▸ chain.2.2.2.1⟩

end Unification.ArrayOrigin
