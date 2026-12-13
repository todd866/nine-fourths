import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A collective gap from reciprocal mixing

One real channel couples to a family with a common diagonal response.
The two input diagonal values can be arbitrary. A mode has a nonzero
central amplitude (bright) or lies in the kernel of the coupling (dark).
The equations are spectral constraints. No evolution variable is needed.

For a physical mass interpretation one must independently calibrate the
centred spectral label as energy and the half-detuning as momentum in units
with propagation speed one. The equations do not select physical spacetime.
-/

noncomputable section
namespace Unification.OscillatorMass

variable {ι : Type*} {g b : ι → ℝ} {x y E a S : ℝ}

/-- Real reciprocal star with uncoupled diagonal entries x and y. -/
structure Mode (g : ι → ℝ) (x y E a : ℝ) (b : ι → ℝ) : Prop where
  nonzero : a ≠ 0 ∨ ∃ i, b i ≠ 0
  finitePower : Summable fun i => b i ^ 2
  central : HasSum (fun i => g i * b i) ((E - x) * a)
  side : ∀ i, (E - y) * b i = g i * a

/-- Eliminate the side amplitudes before choosing any coordinate system. -/
theorem Mode.product (h : Mode g x y E a b) (ha : a ≠ 0)
    (power : HasSum (fun i => g i ^ 2) S) : (E-x)*(E-y) = S := by
  have t : HasSum (fun i => g i ^ 2 * a) ((E-x)*a*(E-y)) := by
    apply (h.central.mul_right (E-y)).congr_fun
    intro i
    calc
      _ = (g i * a)*g i := by ring
      _ = _ := by rw [← h.side]; ring
  apply mul_right_cancel₀ ha
  linarith only [t.unique (power.mul_right a)]

/-- A nontrivial dark mode must have label y and zero net drive. -/
theorem Mode.dark (h : Mode g x y E a b) (ha : a = 0) :
    E = y ∧ HasSum (fun i => g i * b i) 0 := by
  obtain ⟨i, hi⟩ := h.nonzero.resolve_left (not_not.mpr ha)
  have hz := h.side i
  rw [ha,mul_zero] at hz
  exact ⟨sub_eq_zero.mp ((mul_eq_zero.mp hz).resolve_right hi),
    by simpa [ha] using h.central⟩

/-- Converse at positive power. Every root has an explicit finite-power mode. -/
theorem realize (power : HasSum (fun i => g i ^ 2) S) (hs : 0 < S)
    (root : (E-x)*(E-y) = S) : Mode g x y E (E-y) g ∧ E-y ≠ 0 := by
  have hy : E-y ≠ 0 := by
    intro bad
    rw [bad,mul_zero] at root
    exact hs.ne root
  refine ⟨⟨Or.inl hy,power.summable,?_,fun i => mul_comm _ _⟩,hy⟩
  rw [root]
  simpa only [pow_two] using power

/-- Only central visibility is tested. Multiplicities and dark modes are discarded. -/
def BrightAt (g : ι → ℝ) (x y E : ℝ) : Prop :=
  ∃ a b, Mode g x y E a b ∧ a ≠ 0

/-- For positive total power a single effective link gives exactly the
    same bright spectral labels, even for an infinite index type. -/
theorem compress (power : HasSum (fun i => g i ^ 2) S) (hs : 0 < S) :
    BrightAt g x y E ↔ BrightAt (fun _ : Unit => Real.sqrt S) x y E := by
  have one : HasSum (fun _ : Unit => Real.sqrt S ^ 2) S := by
    simp [Real.sq_sqrt hs.le]
  constructor
  · rintro ⟨u,v,h,hu⟩
    exact ⟨_,_,realize one hs (h.product hu power)⟩
  · rintro ⟨u,v,h,hu⟩
    exact ⟨_,_,realize power hs (h.product hu one)⟩

/-- On opposite branches a mode has zero residual exactly when the
    coupling power vanishes or the central channel is dark. -/
theorem Mode.gapless_iff {p : ℝ} (h : Mode g p (-p) E a b)
    (power : HasSum (fun i => g i ^ 2) S) :
    E^2 - p^2 = 0 ↔ S = 0 ∨ a = 0 := by
  by_cases ha : a = 0
  · simp [(h.dark ha).1,ha]
  · have eq : E^2 - p^2 = S := by linarith only [h.product ha power]
    simp [eq,ha]

/-- The two diagonal entries set the centre and detuning.
    The residual squared gap is exactly the coupling power. -/
theorem Mode.gap (h : Mode g x y E a b) (ha : a ≠ 0)
    (power : HasSum (fun i => g i ^ 2) S) :
    (E - (x+y)/2)^2 - ((x-y)/2)^2 = S := by
  rw [← h.product ha power]
  ring

/-- The sides and the centre have opposite signed detunings.
    Positive power yields a bright mode at every real detuning. -/
theorem branch (power : HasSum (fun i => g i ^ 2) S) (hs : 0 < S) (p : ℝ) :
    ∃ a b, Mode g p (-p) (Real.sqrt (p^2+S)) a b ∧ a ≠ 0 := by
  have eq : (Real.sqrt (p^2+S)-p)*(Real.sqrt (p^2+S)- -p) = S := by
    linarith only [Real.sq_sqrt (show 0 ≤ p^2+S by positivity)]
  exact ⟨_,_,realize power hs eq⟩

/-- The minimum squared bright frequency over detunings is attained.
    This is the square of the half-gap, in the centred convention. -/
theorem minimum (power : HasSum (fun i => g i ^ 2) S) (hs : 0 < S) :
    IsLeast {r : ℝ | ∃ (p E a : ℝ) (b : ι → ℝ),
      Mode g p (-p) E a b ∧ a ≠ 0 ∧ r = E^2} S := by
  obtain ⟨a,b,h,ha⟩ := branch power hs 0
  refine ⟨⟨0,_,a,b,h,ha,?_⟩,?_⟩
  · simp [Real.sq_sqrt hs.le]
  · rintro r ⟨p,e,u,w,mode,hu,rfl⟩
    linarith only [mode.product hu power,sq_nonneg p]

/-- Sum the side equations against their own amplitudes. -/
theorem Mode.balance (h : Mode g x y E a b) :
    (E-y) * (∑' i, b i ^ 2) = (E-x)*a^2 := by
  have t : HasSum (fun i => (E-y) * b i ^ 2) ((E-x)*a*a) := by
    apply (h.central.mul_right a).congr_fun
    intro i
    calc
      _ = ((E-y)*b i)*b i := by ring
      _ = _ := by rw [h.side]; ring
  have eq := (h.finitePower.hasSum.mul_left (E-y)).unique t
  rw [eq]
  ring

/-- Normalised bright-mode weights reproduce the invariant of two opposite
    null contributions. Their energies are E times the respective weights. -/
theorem Mode.null_pair {p : ℝ} (h : Mode g p (-p) E a b) (ha : a ≠ 0)
    (power : HasSum (fun i => g i ^ 2) S) (hn : a^2 + (∑' i, b i ^ 2) = 1) :
    E*a^2 = (E+p)/2 ∧ E*(∑' i, b i ^ 2) = (E-p)/2 ∧
    4*(E*a^2)*(E*(∑' i, b i ^ 2)) = S := by
  have l : E*a^2 = (E+p)/2 := by linarith only [h.balance,congrArg (fun v => (E+p)*v) hn]
  have r : E*(∑' i, b i ^ 2) = (E-p)/2 := by
    linarith only [l,congrArg (fun v => E*v) hn]
  refine ⟨l,r,?_⟩
  rw [l,r,← h.product ha power]
  ring

/-- Both links equal one. A cancelling side combination is gapless. -/
theorem dark_example (p : ℝ) :
    Mode (fun _ : Bool => (1:ℝ)) p (-p) (-p) 0 (fun i => if i then 1 else -1) := by
  refine ⟨Or.inr ⟨true,by simp⟩, (hasSum_fintype _).summable,?_,fun i => by simp⟩
  simpa using (hasSum_fintype (fun i : Bool => (1:ℝ) * (if i then 1 else -1)))

/-- Countably many nonzero links with finite total power. -/
theorem geometric_power : HasSum (fun i : ℕ => ((1/2:ℝ)^i)^2) (4/3) := by
  have h := hasSum_geometric_of_lt_one (r := (1/2:ℝ)^2) (by norm_num) (by norm_num)
  rw [show (4/3:ℝ) = (1-(1/2:ℝ)^2)⁻¹ by norm_num]
  exact h.congr_fun fun i => by rw [← pow_mul, ← pow_mul, Nat.mul_comm]

/-- The same finite gap is attained at zero detuning. -/
theorem geometric_example :
    IsLeast {r : ℝ | ∃ (p E a : ℝ) (b : ℕ → ℝ),
      Mode (fun i => (1/2:ℝ)^i) p (-p) E a b ∧ a ≠ 0 ∧ r = E^2} (4/3) := by
  exact minimum geometric_power (by norm_num)

/-- One link and infinitely many links cannot be told apart by any
    scan of the bright spectral labels in this example. -/
theorem geometric_compression (x y E : ℝ) :
    BrightAt (fun i : ℕ => (1/2:ℝ)^i) x y E ↔
      BrightAt (fun _ : Unit => Real.sqrt (4/3)) x y E :=
  compress geometric_power (by norm_num)

/-- Disable the largest individual link of each realization.
    At zero detuning the infinite tail still supports a positive bright
    label, while the one-link model with its only link off cannot. -/
theorem cut_test :
    BrightAt (fun i : ℕ => (1/2:ℝ)^(i+1)) 0 0 (Real.sqrt (1/3)) ∧
    ¬ BrightAt (fun _ : Unit => (0:ℝ)) 0 0 (Real.sqrt (1/3)) := by
  have tail : HasSum (fun i : ℕ => ((1/2:ℝ)^(i+1))^2) (1/3) := by
    have h := geometric_power.mul_right (1/4)
    rw [show (4/3:ℝ)*(1/4) = 1/3 by norm_num] at h
    exact h.congr_fun fun i => by rw [pow_succ]; ring
  constructor
  · simpa [BrightAt] using branch tail (by norm_num) 0
  · rintro ⟨u,v,h,hu⟩
    have zero : HasSum (fun _ : Unit => (0:ℝ)^2) 0 := by simp
    have eq := h.product hu zero
    linarith only [eq,Real.sq_sqrt (show (0:ℝ) ≤ 1/3 by norm_num)]

/-- At equal slopes a coupling shifts two parallel branches. A split
    at p = 0 alone does not identify an invariant dispersion. -/
theorem parallel_control (power : HasSum (fun i => g i ^ 2) S) (hs : 0 < S) (p : ℝ) :
    (∃ a b, Mode g p p (p+Real.sqrt S) a b ∧ a ≠ 0) ∧
    (p+Real.sqrt S)^2 - p^2 = S + 2*p*Real.sqrt S := by
  have eq : (p+Real.sqrt S-p)*(p+Real.sqrt S-p) = S := by
    simpa [pow_two] using Real.sq_sqrt hs.le
  exact ⟨⟨_,_,realize power hs eq⟩,by linarith only [Real.sq_sqrt hs.le]⟩

/-- Two opposite independent null energies already yield a positive
    composite invariant. This calculation requires no mixer. -/
theorem free_pair {l r : ℝ} (hl : 0 < l) (hr : 0 < r) :
    (l+r)^2 - (l-r)^2 = 4*l*r ∧ 0 < (l+r)^2 - (l-r)^2 := by
  have eq : (l+r)^2 - (l-r)^2 = 4*l*r := by ring
  exact ⟨eq,by rw [eq]; positivity⟩

/-! ### Optional independent records
A squared overlap lies in [0,1]. Independent writes and invariance
under splitting a strength into two contributions motivate multiplication.
The response scale is independent of the coupling spectrum. -/

structure Law (F : ℝ → ℝ) : Prop where
  range : ∀ x, 0 ≤ x → 0 ≤ F x ∧ F x ≤ 1
  reference : 0 < F 1
  split : ∀ x y, 0 ≤ x → 0 ≤ y → F (x+y) = F x * F y

/-- No finite onset of perfect distinction for a scalar multiplicative
    overlap, even without the positive reference assumed by Law. -/
theorem no_threshold {F : ℝ → ℝ}
    (split : ∀ x y, 0 ≤ x → 0 ≤ y → F (x+y) = F x * F y)
    {s : ℝ} (hs : 0 < s) (zero : F s = 0) {t : ℝ} (ht : 0 < t) :
    F t = 0 := by
  by_contra h
  have nat (n : ℕ) : F ((n:ℝ)*t) ≠ 0 := by
    induction n with
    | zero =>
      have base := split 0 t le_rfl ht.le
      rw [zero_add] at base
      rw [Nat.cast_zero,zero_mul]
      intro bad
      rw [bad,zero_mul] at base
      exact h base
    | succ n ih =>
      rw [Nat.cast_succ,add_mul,one_mul,split _ _ (by positivity) ht.le]
      exact mul_ne_zero ih h
  obtain ⟨n, hn⟩ := exists_nat_gt (s/t)
  have large := (div_lt_iff₀ ht).mp hn
  have step := split s (n*t-s) hs.le (by linarith)
  rw [add_sub_cancel,zero,zero_mul] at step
  exact nat n step

theorem Law.positive {F : ℝ → ℝ} (h : Law F) {u : ℝ} (hu : 0 ≤ u) : 0 < F u := by
  refine lt_of_le_of_ne (h.range u hu).1 ?_
  intro eq
  rcases hu.eq_or_lt with rfl | hp
  · have e := h.split 0 1 le_rfl zero_le_one
    rw [zero_add,← eq,zero_mul] at e
    exact h.reference.ne' e
  · exact h.reference.ne' (no_threshold h.split hp eq.symm zero_lt_one)

/-- Nonnegative additive response on the half line, without differentiability. -/
theorem additive_linear (g : ℝ → ℝ) (pos : ∀ x, 0 ≤ x → 0 ≤ g x)
    (add : ∀ x y, 0 ≤ x → 0 ≤ y → g (x+y) = g x + g y) {x : ℝ} (hx : 0 ≤ x) :
    g x = x*g 1 := by
  have mono : ∀ a b, 0 ≤ a → a ≤ b → g a ≤ g b := by
    intro a b ha hab
    have h := add a (b-a) ha (by linarith)
    rw [add_sub_cancel] at h
    linarith [pos (b-a) (by linarith)]
  have mul : ∀ n : ℕ, ∀ t : ℝ, 0 ≤ t → g (n*t) = n*g t := by
    intro n t ht
    induction n with
    | zero =>
      have e := add 0 0 le_rfl le_rfl
      simp only [zero_add] at e
      simp only [Nat.cast_zero,zero_mul]
      linarith
    | succ n ih =>
      rw [Nat.cast_succ,add_mul,one_mul,add _ _ (by positivity) ht,ih,add_mul,one_mul]
  have nat (n : ℕ) : g n = n*g 1 := by simpa using mul n 1 zero_le_one
  have squeeze (n : ℕ) : n*(g x-x*g 1) ≤ g 1 ∧ n*(x*g 1-g x) ≤ g 1 := by
    let k := ⌊(n:ℝ)*x⌋₊
    have lo : (k:ℝ) ≤ n*x := Nat.floor_le (by positivity)
    have hi : (n:ℝ)*x < (k:ℝ)+1 := Nat.lt_floor_add_one _
    have l := mono _ _ (by positivity) lo
    have u := mono _ _ (by positivity) hi.le
    rw [nat,mul n x hx] at l
    rw [mul n x hx,← Nat.cast_succ,nat,Nat.cast_succ] at u
    have hz := pos 1 zero_le_one
    constructor
    · linarith [mul_le_mul_of_nonneg_right lo hz]
    · linarith [mul_le_mul_of_nonneg_right hi.le hz]
  have narrow (a : ℝ) (h : ∀ n : ℕ, n*a ≤ g 1) : a ≤ 0 := by
    by_contra! ha
    obtain ⟨n, hn⟩ := exists_nat_gt (g 1/a)
    exact (not_lt.mpr (h n)) ((div_lt_iff₀ ha).mp hn)
  linarith [narrow _ (fun n => (squeeze n).1),narrow _ (fun n => (squeeze n).2)]

theorem overlap_exponential {F : ℝ → ℝ} (h : Law F) :
    ∃ k : ℝ, 0 ≤ k ∧ ∀ x, 0 ≤ x → F x = Real.exp (-k*x) := by
  let g (t : ℝ) := -Real.log (F t)
  have hz : ∀ t, 0 ≤ t → 0 ≤ g t := by
    intro t ht
    exact neg_nonneg.mpr (Real.log_nonpos (h.range t ht).1 (h.range t ht).2)
  have hsum : ∀ x y, 0 ≤ x → 0 ≤ y → g (x+y) = g x + g y := by
    intro x y hx hy
    unfold g
    rw [h.split x y hx hy,Real.log_mul (h.positive hx).ne' (h.positive hy).ne']
    ring
  refine ⟨g 1,hz 1 zero_le_one,?_⟩
  intro x hx
  have r := additive_linear g hz hsum hx
  have a : -g 1*x = Real.log (F x) := by
    change -Real.log (F x) = _ at r
    linarith
  rw [a,Real.exp_log (h.positive hx)]

/-- One response constant works for all bright modes of all finite or
    square-summable families of the given index type. -/
theorem readout {F : ℝ → ℝ} (law : Law F) :
    ∃ k : ℝ, 0 ≤ k ∧ ∀ (g : ι → ℝ) (S p E a : ℝ) (b : ι → ℝ),
    HasSum (fun i => g i ^ 2) S → Mode g p (-p) E a b → a ≠ 0 →
    F (E^2-p^2) = Real.exp (-k*S) ∧ 0 < F (E^2-p^2) := by
  obtain ⟨k,hk,eq⟩ := overlap_exponential law
  refine ⟨k,hk,?_⟩
  intro g' s p e u v pow mode hu
  have hs : 0 ≤ s := by rw [← pow.tsum_eq]; exact tsum_nonneg fun i => sq_nonneg _
  have iden : e^2-p^2 = s := by linarith only [mode.product hu pow]
  rw [iden]
  exact ⟨eq s hs,law.positive hs⟩

end Unification.OscillatorMass

#print axioms Unification.OscillatorMass.Mode.product
#print axioms Unification.OscillatorMass.Mode.dark
#print axioms Unification.OscillatorMass.realize
#print axioms Unification.OscillatorMass.compress
#print axioms Unification.OscillatorMass.Mode.gapless_iff
#print axioms Unification.OscillatorMass.Mode.gap
#print axioms Unification.OscillatorMass.branch
#print axioms Unification.OscillatorMass.minimum
#print axioms Unification.OscillatorMass.Mode.balance
#print axioms Unification.OscillatorMass.Mode.null_pair
#print axioms Unification.OscillatorMass.dark_example
#print axioms Unification.OscillatorMass.geometric_power
#print axioms Unification.OscillatorMass.geometric_example
#print axioms Unification.OscillatorMass.geometric_compression
#print axioms Unification.OscillatorMass.cut_test
#print axioms Unification.OscillatorMass.parallel_control
#print axioms Unification.OscillatorMass.free_pair
#print axioms Unification.OscillatorMass.no_threshold
#print axioms Unification.OscillatorMass.Law.positive
#print axioms Unification.OscillatorMass.additive_linear
#print axioms Unification.OscillatorMass.overlap_exponential
#print axioms Unification.OscillatorMass.readout
