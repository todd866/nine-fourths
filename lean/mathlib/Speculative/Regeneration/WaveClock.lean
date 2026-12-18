import Speculative.Regeneration.ClockAlignment
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring

/-!
# Transient phase agreement by a reversible nearest-neighbour wave

Every site gets the full sum of the initial packets simultaneously on
an odd ring. The complementary wave layer retains the spatial information.
A phase-difference encoding produces an anonymous clock reading over a
prime field, with no privileged initial phase or site.
-/

namespace Speculative.Regeneration.WaveClock

open ClockAlignment Finset

variable {n : ℕ} {G : Type*} [AddCommGroup G]

/-- Current amplitude and the preceding one, at every site. -/
structure Wave (n : ℕ) (G : Type*) where
  now : ZMod n → G
  prev : ZMod n → G

def tick (s : Wave n G) : Wave n G :=
  ⟨fun i => s.now (i-1) + s.now (i+1) - s.prev i, s.now⟩

def back (s : Wave n G) : Wave n G :=
  ⟨s.prev, fun i => s.prev (i-1) + s.prev (i+1) - s.now i⟩

theorem inverse (s : Wave n G) : back (tick s) = s ∧ tick (back s) = s := by
  simp [back, tick]

def pulse (x : ZMod n → G) : ℕ → Wave n G
  | 0 => ⟨x, fun i => -x i⟩
  | t+1 => tick (pulse x t)

/-- One characteristic moves at exactly one site per tick. -/
theorem characteristic (x : ZMod n → G) (t : ℕ) (i : ZMod n) :
    (pulse x t).now i - (pulse x t).prev (i-1) =
      x (i+t) + x (i+t-1) := by
  induction t generalizing i with
  | zero => simp [pulse]
  | succ t ih =>
    have e := ih (i+1)
    rw [add_sub_cancel_right] at e
    simp only [pulse, tick, Nat.cast_succ]
    rw [show i+(↑t+1) = i+1+t by abel, ← e]
    abel

/-- The field seen at time t is a centred window sum of length 2t+1,
including multiplicities once the waves have travelled around the ring. -/
theorem window (x : ZMod n → G) (t : ℕ) (i : ZMod n) :
    (pulse x t).now i = ∑ j ∈ range (2*t+1), x (i - (t : ZMod n) + j) := by
  induction t generalizing i with
  | zero => simp [pulse]
  | succ t ih =>
    have e := characteristic x t (i+1)
    rw [add_sub_cancel_right] at e
    simp only [pulse, tick]
    rw [add_sub_assoc, e, show 2*(t+1)+1 = (2*t+1)+1+1 by omega,
        sum_range_succ, sum_range_succ, ih]
    have start : i - ((↑(t+1 : ℕ)) : ZMod n) = i-1-(t : ZMod n) := by
      rw [Nat.cast_succ]
      abel
    rw [start]
    have h : i-1-(t : ZMod n) + ↑(2*t+1 : ℕ) = i+1+t-1 := by push_cast; ring
    have g : i-1-(t : ZMod n) + ↑(2*t+1+1 : ℕ) = i+1+t := by push_cast; ring
    rw [h, g]
    abel

variable [NeZero n]

theorem lap (x : ZMod n → G) (i : ZMod n) :
    (∑ j ∈ range n, x (i+j)) = ∑ j, x j := by
  refine sum_bij (fun j _ => i + (j : ZMod n)) (fun _ _ => mem_univ _) ?_ ?_ (fun _ _ => rfl)
  · intro t ht u hu e
    have h := congrArg ZMod.val (add_left_cancel e)
    simpa only [ZMod.val_natCast_of_lt (mem_range.mp ht),
      ZMod.val_natCast_of_lt (mem_range.mp hu)] using h
  · intro j _
    exact ⟨(j-i).val, mem_range.mpr (ZMod.val_lt _), by simp⟩

theorem focus (x : ZMod n → G) (t : ℕ) (h : 2*t+1 = n) (i : ZMod n) :
    (pulse x t).now i = ∑ j, x j := by
  rw [window, h, lap]

theorem next_lap (x : ZMod n → G) (t : ℕ) (i : ZMod n) :
    (pulse x (t+n)).now i = (pulse x t).now i + ((∑ j, x j) + ∑ j, x j) := by
  rw [window, window, show 2*(t+n)+1 = n + (n + (2*t+1)) by omega,
      sum_range_add, sum_range_add]
  simp only [Nat.cast_add, ZMod.natCast_self, zero_add, add_zero]
  rw [lap]
  abel

/-- The same forward dynamics restores both layers when n kills the
packet group. No prescribed reversal of the motion is used. -/
theorem returns (x : ZMod n → G) (hp : ∀ v : G, n • v = 0) :
    pulse x (n*n) = pulse x 0 := by
  have iter (k : ℕ) (i : ZMod n) :
      (pulse x (k*n)).now i = x i + k • ((∑ j, x j) + ∑ j, x j) := by
    induction k with
    | zero => simp [pulse]
    | succ k ih => rw [Nat.succ_mul, next_lap, ih, succ_nsmul, add_assoc]
  have h : (pulse x (n*n)).now = x := by
    funext i
    rw [iter, hp, add_zero]
  have g : (pulse x (n*n)).prev = fun i => -x i := by
    funext i
    have e := characteristic x (n*n) (i+1)
    simp only [h, Nat.cast_mul, ZMod.natCast_self, mul_zero, add_zero, add_sub_cancel_right] at e
    exact neg_injective (by rw [neg_neg]; exact add_left_cancel (show
      x (i+1) + -(pulse x (n*n)).prev i = x (i+1) + x i by simpa [sub_eq_add_neg] using e))
  let s := pulse x (n*n)
  change Wave.mk s.now s.prev = _
  rw [show s.now = _ from h, show s.prev = _ from g]
  rfl

/-! ## A local encoding for anonymous phases

The index d is a phase difference, never a site address. Each bin stores a
count and the sum of the phases contributing to it, in the same field. -/

abbrev Bank (n : ℕ) := ZMod n → ZMod n × ZMod n

def slope (x : Clocks n n) (i : ZMod n) := x (i+1) - x i

def packet (x : Clocks n n) (i : ZMod n) : Bank n :=
  fun d => if slope x i = d then (1, x i) else (0,0)

def total (x : Clocks n n) : Bank n := ∑ i, packet x i

def counts (s : Bank n) (d : ZMod n) := (s d).1

/-- The first nonempty bin in residue order, using only the counts.
Zero is a harmless default if all counts vanish. -/
noncomputable def first (c : ZMod n → ZMod n) : ZMod n := by
  classical
  exact if h : ∃ k : ℕ, c k ≠ 0 then ↑(Nat.find h) else 0

theorem first_ne {c : ZMod n → ZMod n} (h : ∃ d, c d ≠ 0) :
    c (first c) ≠ 0 := by
  obtain ⟨d, hd⟩ := h
  have e : ∃ k : ℕ, c k ≠ 0 := ⟨d.val, by simpa using hd⟩
  unfold first
  rw [dite_eq_left e]
  exact Nat.find_spec e

/-- Read only the local wave. If no count is nonzero, keep the local phase. -/
noncomputable def reading (s : Bank n) (localPhase : ZMod n) :=
  let d := first (counts s)
  if counts s d = 0 then localPhase else (s d).2 * (counts s d)⁻¹

noncomputable def display (x : Clocks n n) (t : ℕ) : Clocks n n :=
  fun i => reading ((pulse (packet x) t).now i) (x i) + (t : ZMod n)

theorem count_eq (x : Clocks n n) (d : ZMod n) :
    counts (total x) d = (↑(univ.filter (fun i => slope x i = d)).card : ZMod n) := by
  unfold counts total
  rw [Finset.sum_apply, Prod.fst_sum, card_filter, Nat.cast_sum]
  apply sum_congr rfl
  intro i _
  by_cases h : slope x i = d <;> simp [packet, h]

/-- Two distinct slopes ensure that some bin contains between 1 and n-1
samples. Its count survives reduction modulo n. -/
theorem usable (x : Clocks n n) (i j : ZMod n) (ne : slope x i ≠ slope x j) :
    ∃ d, counts (total x) d ≠ 0 := by
  refine ⟨slope x i, ?_⟩
  let s := univ.filter (fun k => slope x k = slope x i)
  have pos : 0 < s.card := card_pos.mpr ⟨i, by simp [s]⟩
  have lt : s.card < n := by
    have sub : s ⊂ univ := ssubset_iff_of_subset (subset_univ _)
      |>.mpr ⟨j, mem_univ _, by simp [s, Ne.symm ne]⟩
    simpa using card_lt_card sub
  rw [count_eq]
  change (s.card : ZMod n) ≠ 0
  intro h
  have e := ZMod.val_natCast_of_lt lt
  rw [h, ZMod.val_zero] at e
  omega

/-- At the focus time every site reads the same field average when the
slope is not constant. For prime n the nonzero count is invertible. -/
theorem agree (x : Clocks n n) (t : ℕ) (ht : 2*t+1 = n)
    (h : ∃ i j, slope x i ≠ slope x j) :
    ∃ q, display x t = fun _ => q := by
  obtain ⟨i,j,hij⟩ := h
  have hne := first_ne (usable x i j hij)
  let d := first (counts (total x))
  refine ⟨(total x d).2 * (counts (total x) d)⁻¹ + t, ?_⟩
  funext k
  unfold display
  rw [focus _ t ht]
  change reading (total x) (x k) + _ = _
  simp [reading, hne, d]

/-- A constant nonzero phase increment along every edge. -/
def Wound (x : Clocks n n) : Prop := ∃ d, d ≠ 0 ∧ ∀ i, slope x i = d

omit [NeZero n] in
/-- No deterministic output field that respects both shifts can be
constant on a wound input. This includes nonlocal maps. -/
theorem obstruction (F : Clocks n n → Clocks n n)
    (space : ∀ x d, F (fun i => x (i+d)) = fun i => F x (i+d))
    (phase : ∀ x d, F (fun i => x i + d) = fun i => F x i + d)
    (x : Clocks n n) (hx : Wound x) : ¬ ∃ q, F x = fun _ => q := by
  obtain ⟨d,ne,h⟩ := hx
  have e : (fun i => x (i+1)) = fun i => x i + d := by
    funext i
    rw [← h i, slope, add_sub_cancel]
  have g := (space x 1).symm.trans ((congrArg F e).trans (phase x d))
  rintro ⟨q,hq⟩
  have u := congrFun g 0
  rw [hq] at u
  exact ne (add_left_cancel (show q + d = q + 0 by simpa using u.symm))

theorem zero_slope (x : Clocks n n) (hx : ∀ i, slope x i = 0) :
    x = fun _ => x 0 := by
  have e (k : ℕ) : x (k : ZMod n) = x 0 := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Nat.cast_succ, sub_eq_zero.mp (hx (k : ZMod n)), ih]
  funext i
  simpa using e i.val

omit [NeZero n] in
/-- Rotating the labels simply rotates the output, even before focus. -/
theorem rotate_display (t : ℕ) (x : Clocks n n) (d : ZMod n) :
    display (fun i => x (i+d)) t = fun i => display x t (i+d) := by
  have h (j : ZMod n) : packet (fun i => x (i+d)) j = packet x (j+d) := by
    funext k
    simp only [packet, slope, show j+1+d = j+d+1 by abel]
    rfl
  funext i
  simp only [display, window, h, show ∀ j : ℕ,
      i - (t : ZMod n) + j + d = i+d - (t : ZMod n) + j from fun j => by abel]

/-- Change of phase origin adds c units per contributing clock
to the second component of each bin. -/
def move (c : ZMod n) : Bank n →+ Bank n where
  toFun s d := ((s d).1, (s d).2 + c * (s d).1)
  map_zero' := by ext <;> simp
  map_add' := by
    intros
    ext <;> simp
    ring

omit [NeZero n] in
theorem move_packet (x : Clocks n n) (c i : ZMod n) :
    packet (fun j => x j + c) i = move c (packet x i) := by
  funext d
  by_cases h : slope x i = d <;> simp [packet, slope, move] at h ⊢ <;> simp [h]

omit [NeZero n] in
/-- In a prime field, division by the chosen bin size exactly cancels
the multiplicity of the origin change. -/
theorem reading_shift [Fact n.Prime] (c q : ZMod n) (s : Bank n) :
    reading (move c s) (q+c) = reading s q + c := by
  have same : counts (move c s) = counts s := rfl
  unfold reading
  simp only [same]
  by_cases h : counts s (first (counts s)) = 0
  · simp [h]
  · simp only [ite_eq_right h]
    change ((s (first (counts s))).2 + c * counts s (first (counts s))) * _ = _
    rw [add_mul, mul_assoc, mul_inv_cancel₀ h, mul_one]

omit [NeZero n] in
theorem phase_display [Fact n.Prime] (t : ℕ) (x : Clocks n n) (c : ZMod n) :
    display (fun i => x i + c) t = fun i => display x t i + c := by
  funext i
  simp only [display, window, move_packet, ← map_sum, reading_shift]
  abel

/-- The wave agrees at its focus exactly on the inputs where agreement
is compatible with both shift symmetries. This is a transient reading. -/
theorem agreement_iff [Fact n.Prime] (t : ℕ) (ht : 2*t+1 = n) (x : Clocks n n) :
    (∃ q, display x t = fun _ => q) ↔ ¬ Wound x := by
  constructor
  · intro h hw
    exact obstruction (fun y => display y t) (rotate_display t) (phase_display t) x hw h
  · intro h
    by_cases diff : ∃ i j, slope x i ≠ slope x j
    · exact agree x t ht diff
    · have all (i) : slope x i = slope x 0 := by
        by_contra ne
        exact diff ⟨i,0,ne⟩
      have z : slope x 0 = 0 := by
        by_contra ne
        exact h ⟨slope x 0, ne, all⟩
      have flat := zero_slope x (fun i => (all i).trans z)
      refine ⟨reading (total x) (x 0) + (t : ZMod n), ?_⟩
      funext i
      unfold display
      rw [focus _ t ht, show x i = x 0 from congrFun flat i]
      rfl

/-- All accumulated phase information is restored by forward evolution. -/
theorem bank_return (x : Clocks n n) :
    pulse (packet x) (n*n) = pulse (packet x) 0 := by
  apply returns
  intro v
  funext d
  change n • v d = (0 : ZMod n × ZMod n)
  ext <;> simp [nsmul_eq_mul]

/-- If any deterministic rule respecting both shifts can align this
input, the same fixed wave rule aligns it at the focus time. -/
theorem complete [Fact n.Prime] (t : ℕ) (ht : 2*t+1 = n) (x : Clocks n n) :
    (∃ F : Clocks n n → Clocks n n,
        (∀ y d, F (fun i => y (i+d)) = fun i => F y (i+d)) ∧
        (∀ y d, F (fun i => y i + d) = fun i => F y i + d) ∧
        ∃ q, F x = fun _ => q) ↔ ∃ q, display x t = fun _ => q := by
  constructor
  · rintro ⟨F,space,phase,flat⟩
    exact (agreement_iff t ht x).mpr (fun hw => obstruction F space phase x hw flat)
  · exact fun flat => ⟨fun y => display y t, rotate_display t, phase_display t, flat⟩

/-- The visible display itself returns to the original site phases,
as do the two storage layers. Agreement is transient. -/
theorem display_return (x : Clocks n n) : display x (n*n) = x := by
  funext i
  simp only [display, bank_return, pulse, Nat.cast_mul, ZMod.natCast_self, mul_zero, add_zero]
  let d := first (counts (packet x i))
  change (if counts (packet x i) d = 0 then x i
    else (packet x i d).2 * (counts (packet x i) d)⁻¹) = x i
  by_cases h : slope x i = d <;> simp [counts, packet, h]

/-! ## An autonomous implementation

Each site carries a free clock and the two wave layers. During a tick
the clocks advance by one and both layers are expressed in the new
phase origin. Neither the update nor the display reads an elapsed time.
-/

structure Device (n : ℕ) where
  wave : Wave n (Bank n)
  free : Clocks n n

def adjust (c : ZMod n) (s : Wave n (Bank n)) : Wave n (Bank n) :=
  ⟨fun i => move c (s.now i), fun i => move c (s.prev i)⟩

omit [NeZero n] in
theorem adjust_add (c d : ZMod n) (s : Wave n (Bank n)) :
    adjust c (adjust d s) = adjust (d+c) s := by
  have h (v : Bank n) : move c (move d v) = move (d+c) v := by
    funext j
    simp [move, add_mul, add_assoc]
  simp only [adjust, h]

omit [NeZero n] in
theorem adjust_zero (s : Wave n (Bank n)) : adjust 0 s = s := by
  have h (v : Bank n) : move 0 v = v := by
    funext j
    simp [move]
  simp [adjust, h]

omit [NeZero n] in
theorem tick_adjust (c : ZMod n) (s : Wave n (Bank n)) :
    tick (adjust c s) = adjust c (tick s) := by
  simp [tick, adjust, map_sub]

def boot (x : Clocks n n) : Device n := ⟨pulse (packet x) 0, x⟩

def advance (s : Device n) : Device n :=
  ⟨adjust 1 (tick s.wave), fun i => s.free i + 1⟩

def reverseTick (s : Device n) : Device n :=
  ⟨back (adjust (-1) s.wave), fun i => s.free i - 1⟩

noncomputable def showClock (s : Device n) (i : ZMod n) : ZMod n :=
  reading (s.wave.now i) (s.free i)

omit [NeZero n] in
theorem device_inverse (s : Device n) :
    reverseTick (advance s) = s ∧ advance (reverseTick s) = s := by
  simp [reverseTick, advance, adjust_add, adjust_zero, (inverse _).1, (inverse _).2]

def operate (x : Clocks n n) : ℕ → Device n
  | 0 => boot x
  | t+1 => advance (operate x t)

omit [NeZero n] in
theorem coordinates (x : Clocks n n) (t : ℕ) :
    operate x t = ⟨adjust (t : ZMod n) (pulse (packet x) t),
      fun i => x i + (t : ZMod n)⟩ := by
  induction t with
  | zero => simp [operate, boot, adjust_zero]
  | succ t ih =>
    rw [operate, ih]
    simp only [advance, tick_adjust, adjust_add, Nat.cast_succ, add_assoc]
    rfl

omit [NeZero n] in
theorem autonomous_reading [Fact n.Prime] (x : Clocks n n) (t : ℕ) :
    showClock (operate x t) = display x t := by
  funext i
  rw [coordinates]
  exact reading_shift _ _ _

theorem device_agreement [Fact n.Prime] (t : ℕ) (ht : 2*t+1 = n) (x : Clocks n n) :
    (∃ q, showClock (operate x t) = fun _ => q) ↔ ¬ Wound x := by
  rw [autonomous_reading, agreement_iff t ht]

theorem device_return (x : Clocks n n) : operate x (n*n) = boot x := by
  rw [coordinates, bank_return]
  simp [boot, adjust_zero]

/-- At each focus the same packet sum reappears with odd multiplicity. -/
theorem repeated_focus (x : ZMod n → G) (m : ℕ) (hm : 2*m+1 = n)
    (k : ℕ) (i : ZMod n) :
    (pulse x (m+k*n)).now i = (2*k+1) • (∑ j, x j) := by
  induction k with
  | zero => simp [focus x m hm i]
  | succ k ih =>
    rw [Nat.succ_mul, ← Nat.add_assoc, next_lap, ih,
        show 2*(k+1)+1 = (2*k+1)+2 by omega, add_smul (2*k+1) 2, two_smul]

/-- At the middle focus the amplitude vanishes in all bins. The
fallback clock shows the initial relative phases, even if the earlier
focus gave complete agreement. -/
theorem middle (x : Clocks n n) (m : ℕ) (hm : 2*m+1 = n) :
    display x (m+m*n) = fun i => x i + (m : ZMod n) := by
  have zero (v : Bank n) : n • v = 0 := by
    funext d
    change n • v d = (0 : ZMod n × ZMod n)
    ext <;> simp [nsmul_eq_mul]
  funext i
  unfold display
  rw [repeated_focus _ m hm m i, hm, zero]
  have red : reading (0 : Bank n) (x i) = x i := by
    simp [reading, counts]
  rw [red]
  simp

/-- Away from the zero multiplicity, a nonzero common scaling cannot
destroy the availability of a count. -/
theorem later_agreement [Fact n.Prime] (x : Clocks n n) (m : ℕ) (hm : 2*m+1 = n)
    (k : ℕ) (nz : (↑(2*k+1 : ℕ) : ZMod n) ≠ 0) :
    (∃ q, display x (m+k*n) = fun _ => q) ↔ ¬ Wound x := by
  constructor
  · intro h hw
    exact obstruction (fun y => display y (m+k*n)) (rotate_display _) (phase_display _) x hw h
  · intro h
    let s := (2*k+1) • total x
    have atFocus (i : ZMod n) : (pulse (packet x) (m+k*n)).now i = s :=
      repeated_focus _ m hm k i
    by_cases diff : ∃ i j, slope x i ≠ slope x j
    · obtain ⟨i,j,hij⟩ := diff
      obtain ⟨d,hd⟩ := usable x i j hij
      have nonzero : counts s d ≠ 0 := by
        change (((2*k+1 : ℕ) • (total x d)).1 : ZMod n) ≠ 0
        rw [Prod.smul_fst, nsmul_eq_mul]
        exact mul_ne_zero nz hd
      have ok := first_ne (c := counts s) ⟨d,nonzero⟩
      refine ⟨reading s 0 + (↑(m+k*n : ℕ) : ZMod n), ?_⟩
      funext i
      simp only [display, atFocus, reading, ite_eq_right ok]
    · have z : slope x 0 = 0 := by
        by_contra ne
        exact h ⟨slope x 0, ne, fun i => by by_contra e; exact diff ⟨i,0,e⟩⟩
      have flat := zero_slope x (fun i => by
        rw [← z]
        by_contra e
        exact diff ⟨i,0,e⟩)
      refine ⟨reading s (x 0) + (↑(m+k*n : ℕ) : ZMod n), ?_⟩
      funext i
      rw [display, atFocus, show x i = x 0 from congrFun flat i]

end Speculative.Regeneration.WaveClock

#print axioms Speculative.Regeneration.WaveClock.inverse
#print axioms Speculative.Regeneration.WaveClock.characteristic
#print axioms Speculative.Regeneration.WaveClock.window
#print axioms Speculative.Regeneration.WaveClock.lap
#print axioms Speculative.Regeneration.WaveClock.focus
#print axioms Speculative.Regeneration.WaveClock.next_lap
#print axioms Speculative.Regeneration.WaveClock.returns
#print axioms Speculative.Regeneration.WaveClock.first_ne
#print axioms Speculative.Regeneration.WaveClock.count_eq
#print axioms Speculative.Regeneration.WaveClock.usable
#print axioms Speculative.Regeneration.WaveClock.agree
#print axioms Speculative.Regeneration.WaveClock.obstruction
#print axioms Speculative.Regeneration.WaveClock.zero_slope
#print axioms Speculative.Regeneration.WaveClock.rotate_display
#print axioms Speculative.Regeneration.WaveClock.move_packet
#print axioms Speculative.Regeneration.WaveClock.reading_shift
#print axioms Speculative.Regeneration.WaveClock.phase_display
#print axioms Speculative.Regeneration.WaveClock.agreement_iff
#print axioms Speculative.Regeneration.WaveClock.bank_return
#print axioms Speculative.Regeneration.WaveClock.complete
#print axioms Speculative.Regeneration.WaveClock.display_return
#print axioms Speculative.Regeneration.WaveClock.adjust_add
#print axioms Speculative.Regeneration.WaveClock.adjust_zero
#print axioms Speculative.Regeneration.WaveClock.tick_adjust
#print axioms Speculative.Regeneration.WaveClock.device_inverse
#print axioms Speculative.Regeneration.WaveClock.coordinates
#print axioms Speculative.Regeneration.WaveClock.autonomous_reading
#print axioms Speculative.Regeneration.WaveClock.device_agreement
#print axioms Speculative.Regeneration.WaveClock.device_return
#print axioms Speculative.Regeneration.WaveClock.repeated_focus
#print axioms Speculative.Regeneration.WaveClock.middle
#print axioms Speculative.Regeneration.WaveClock.later_agreement
