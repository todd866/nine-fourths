import Speculative.Regeneration.WaveClock
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.BigOperators

/-!
# Exact hidden-state cost at the wave focus

Uniform readings share equally many preimages. A nonuniform reading
at this time comes from only one winding input. This computes the
least size of a supplementary alphabet permitting lossless recovery.
The bound concerns descriptions, independent of any locality budget.
-/

namespace Speculative.Regeneration.ClockCapacity

open ClockAlignment WaveClock

variable {n : ℕ} [Fact n.Prime]

def ramp (q d : ZMod n) : Clocks n n := fun i => q + d*i

theorem ramp_slope (q d i : ZMod n) : slope (ramp q d) i = d := by
  simp [slope, ramp, mul_add]

theorem from_slope (x : Clocks n n) (d : ZMod n) (h : ∀ i, slope x i = d) :
    x = ramp (x 0) d := by
  have e (k : ℕ) : x (k : ZMod n) = x 0 + d * k := by
    induction k with
    | zero => simp
    | succ k ih =>
      have z := sub_eq_iff_eq_add.mp (h (k : ZMod n))
      rw [Nat.cast_succ, z, ih]
      ring
  funext i
  simpa [ramp] using e i.val

/-- The phase increment survives in the output whenever it is constant. -/
theorem preserved (t : ℕ) (x : Clocks n n) (d : ZMod n) (h : ∀ i, slope x i = d) :
    ∀ i, slope (display x t) i = d := by
  have eq : (fun i => x (i+1)) = fun i => x i + d := by
    funext i
    rw [← h i, slope, add_sub_cancel]
  have e := (rotate_display t x 1).symm.trans
    ((congrArg (fun y => display y t) eq).trans (phase_display t x d))
  intro i
  rw [slope, show display x t (i+1) = _ from congrFun e i, add_sub_cancel_left]

theorem winding_unique (t : ℕ) (x y : Clocks n n) (hx : Wound x) (hy : Wound y)
    (same : display x t = display y t) : x = y := by
  obtain ⟨d,_,xd⟩ := hx
  obtain ⟨e,_,ye⟩ := hy
  have de := (preserved t x d xd 0).symm.trans
    ((congrArg (fun w => slope w 0) same).trans (preserved t y e ye 0))
  subst e
  let c := y 0 - x 0
  have shift : y = fun i => x i + c := by
    funext i
    unfold c
    rw [show y i = _ from congrFun (from_slope y d ye) i,
        show x i = _ from congrFun (from_slope x d xd) i]
    unfold ramp
    abel
  rw [shift, phase_display] at same
  have z : c = 0 := add_left_cancel (show display x t 0 + c = display x t 0 + 0 by
    simpa using (congrFun same 0).symm)
  simpa [z] using shift.symm

noncomputable def blanks (n t : ℕ) [Fact n.Prime] : Finset (Clocks n n) := by
  classical
  exact Finset.univ.filter (fun x => display x t = fun _ => 0)

theorem mem_blanks (t : ℕ) (x : Clocks n n) :
    x ∈ blanks n t ↔ display x t = fun _ => 0 := by
  classical
  simp [blanks]

/-- A uniform output q has a canonical representative at output zero. -/
theorem normalise (t : ℕ) (x : Clocks n n) (q : ZMod n)
    (eq : display x t = fun _ => q) :
    (fun i => x i - q) ∈ blanks n t := by
  rw [mem_blanks]
  simp only [sub_eq_add_neg, phase_display, eq, add_neg_cancel]

/-- Encode the alternatives as a shifted zero-reading word or a ramp
with a nonzero slope. For ramps q is the initial phase at site zero. -/
noncomputable def unpack (n t : ℕ) [Fact n.Prime] :
    ZMod n × (↥(blanks n t) ⊕ {d : ZMod n // d ≠ 0}) → Clocks n n
  | (q, Sum.inl x) => fun i => x.val i + q
  | (q, Sum.inr d) => ramp q d.val

theorem unpack_bijective (t : ℕ) (ht : 2*t+1 = n) :
    Function.Bijective (unpack n t) := by
  have uniform (q : ZMod n) (x : ↥(blanks n t)) :
      display (fun i => x.val i + q) t = fun _ => q := by
    rw [phase_display, (mem_blanks t x.val).mp x.property]
    simp
  have ne (q r : ZMod n) (x : ↥(blanks n t)) (d : {d : ZMod n // d ≠ 0}) :
      (fun i => x.val i + q) ≠ ramp r d.val := by
    intro eq
    have h := uniform q x
    rw [eq] at h
    exact (agreement_iff t ht _).mp ⟨q,h⟩ ⟨d.val,d.property,ramp_slope _ _⟩
  constructor
  · rintro ⟨q,x|d⟩ ⟨r,y|e⟩ h <;> simp only [unpack] at h
    · have qr := congrFun ((uniform q x).symm.trans
        ((congrArg (fun w => display w t) h).trans (uniform r y))) 0
      change q = r at qr
      subst r
      have xy : x = y := Subtype.ext (funext fun i => add_right_cancel (congrFun h i))
      rw [xy]
    · exact (ne q r x e h).elim
    · exact (ne r q y d h.symm).elim
    · have qr : q = r := by simpa [ramp] using congrFun h 0
      have de : d = e := Subtype.ext ((ramp_slope q d.val 0).symm.trans
        ((congrArg (fun w => slope w 0) h).trans (ramp_slope r e.val 0)))
      rw [qr,de]
  · intro x
    by_cases hw : Wound x
    · obtain ⟨d,ne',h⟩ := hw
      exact ⟨(x 0, Sum.inr ⟨d,ne'⟩), (from_slope x d h).symm⟩
    · obtain ⟨q,h⟩ := (agreement_iff t ht x).mpr hw
      exact ⟨(q, Sum.inl ⟨_,normalise t x q h⟩), funext fun i => sub_add_cancel _ _⟩

theorem count (t : ℕ) (ht : 2*t+1 = n) :
    n * ((blanks n t).card + (n-1)) = n^n := by
  classical
  have h := Fintype.card_congr (Equiv.ofBijective _ (unpack_bijective t ht))
  simpa [Clocks, Fintype.card_prod, Fintype.card_sum, Fintype.card_subtype_compl,
    Fintype.card_fun, ZMod.card] using h

/-- Together with the visible clock field, a supplementary label must
distinguish every possible input. -/
def Lossless {H : Type} (t : ℕ) (f : Clocks n n → H) : Prop :=
  Function.Injective (fun x => (display x t, f x))

theorem lower {H : Type} [Fintype H] (t : ℕ) (f : Clocks n n → H)
    (hf : Lossless t f) : (blanks n t).card ≤ Fintype.card H := by
  let g : ↥(blanks n t) → H := fun x => f x.val
  have inj : Function.Injective g := by
    intro x y e
    apply Subtype.ext
    apply hf
    exact Prod.ext (((mem_blanks t x.val).mp x.property).trans
      ((mem_blanks t y.val).mp y.property).symm) e
  simpa using Fintype.card_le_of_injective g inj

/-- The lower bound is attainable. Use the normalised input as a label
for a flat display. A winding display can reuse any one of these labels. -/
theorem exact_labels (t : ℕ) (ht : 2*t+1 = n) :
    ∃ f : Clocks n n → ↥(blanks n t), Lossless t f := by
  classical
  have emptyFlat : ¬ Wound (0 : Clocks n n) := by
    rintro ⟨d,hd,h⟩
    exact hd (by simpa [slope] using (h 0).symm)
  obtain ⟨r,hr⟩ := (agreement_iff t ht _).mpr emptyFlat
  let fallback : ↥(blanks n t) := ⟨_, normalise t 0 r hr⟩
  let f (x : Clocks n n) : ↥(blanks n t) :=
    if e : display x t = fun _ => display x t 0 then
      ⟨_, normalise t x _ e⟩ else fallback
  refine ⟨f, ?_⟩
  intro x y h
  have eq : display x t = display y t := congrArg Prod.fst h
  have label : f x = f y := congrArg Prod.snd h
  by_cases flat : ∃ q, display x t = fun _ => q
  · obtain ⟨q, hx⟩ := flat
    have hy := eq.symm.trans hx
    have ax : display x t = fun _ => display x t 0 := by rw [hx]
    have ay : display y t = fun _ => display y t 0 := by rw [hy]
    simp only [f, dite_eq_left ax, dite_eq_left ay] at label
    have e := congrArg Subtype.val label
    funext i
    have hi : x i - display x t 0 = y i - display y t 0 := congrFun e i
    rw [eq] at hi
    exact sub_left_inj.mp hi
  · have wx : Wound x := by by_contra hx; exact flat ((agreement_iff t ht x).mpr hx)
    have wy : Wound y := by
      by_contra hy
      obtain ⟨q, hq⟩ := (agreement_iff t ht y).mpr hy
      exact flat ⟨q, eq.trans hq⟩
    exact winding_unique t x y wx wy eq

local instance : Fact (Nat.Prime 31) := ⟨by decide⟩

/-- 31 clocks with 31 symbols need exactly 149 supplementary binary
digits at focus, allowing arbitrary encodings of the supplementary label.
This counts representations and gives no implementation cost. -/
theorem capacity31 :
    (blanks 31 15).card = 31^30 - 30 ∧
    2^148 < (blanks 31 15).card ∧ (blanks 31 15).card ≤ 2^149 := by
  have h := count (n := 31) 15 (by decide)
  omega

/-- On 31 sites the 31 odd-multiplicity foci have one exception.
The middle one exposes the original relative phases. At tick 961
the entire autonomous device, including both wave layers, returns. -/
theorem timeline31 (x : Clocks 31 31) :
    (∀ k : ℕ, k < 31 → k ≠ 15 →
      ((∃ q, showClock (operate x (15+k*31)) = fun _ => q) ↔ ¬ Wound x)) ∧
    showClock (operate x 480) = (fun i => x i + 15) ∧
    operate x 961 = boot x := by
  refine ⟨?_, ?_, device_return x⟩
  · intro k ht ne
    rw [autonomous_reading]
    apply later_agreement x 15 (by decide)
    rw [Ne, ZMod.natCast_eq_zero_iff]
    omega
  · rw [autonomous_reading]
    exact middle x 15 (by decide)

end Speculative.Regeneration.ClockCapacity

#print axioms Speculative.Regeneration.ClockCapacity.ramp_slope
#print axioms Speculative.Regeneration.ClockCapacity.from_slope
#print axioms Speculative.Regeneration.ClockCapacity.preserved
#print axioms Speculative.Regeneration.ClockCapacity.winding_unique
#print axioms Speculative.Regeneration.ClockCapacity.mem_blanks
#print axioms Speculative.Regeneration.ClockCapacity.normalise
#print axioms Speculative.Regeneration.ClockCapacity.unpack_bijective
#print axioms Speculative.Regeneration.ClockCapacity.count
#print axioms Speculative.Regeneration.ClockCapacity.lower
#print axioms Speculative.Regeneration.ClockCapacity.exact_labels
#print axioms Speculative.Regeneration.ClockCapacity.capacity31
#print axioms Speculative.Regeneration.ClockCapacity.timeline31
