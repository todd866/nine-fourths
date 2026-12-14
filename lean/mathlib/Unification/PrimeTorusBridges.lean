import Unification.NestedTorus
import Unification.PrimePeriodClocks
import Unification.Vendor.PaperLib.Dynamics.Torus.KroneckerApprox
import Unification.Vendor.PaperLib.Analysis.AlmostPeriodic.Basic
import Unification.Vendor.PaperLib.Analysis.Fourier.BohrAlmostPeriodic
import Unification.Vendor.PaperLib.Dynamics.Ergodic.DyadicSolenoid
import Mathlib.Topology.Instances.AddCircle.Real

/-!
# Prime clocks and the torus library

The prime clocks of `NestedTorus` and `PrimePeriodClocks` meet a vendored torus library:
non-resonance, the lock lattice, almost periodic return and the 2-adic solenoid.

Four pieces of a public Lean library are vendored under `Unification/Vendor/PaperLib`, three
unchanged and one in part, and tied here to the prime clocks. The library calls a frequency vector
*non-resonant* when no nonzero integer combination of its entries is an integer. It defines Bohr
almost periodic functions and identifies the doubling solenoid with an adelic quotient.

**THEOREM.** For a finite family of distinct primes, the frequencies `log (p i) / c` are
non-resonant if `c` lies outside the rational span of the prime logarithms. The scale `log q` works
for any prime `q` outside the family. The span condition is also necessary when the family is
nonempty. The empty family is non-resonant even at `c = 0`.

**THEOREM.** A family `θ` is non-resonant exactly when the lock lattice of the family with a unit
clock adjoined is zero: `lockLattice (Option.elim' 1 θ) = ⊥`. For `θ` on its own a zero lock
lattice is necessary and not sufficient: a clock of half a turn has no lock and is resonant.

**THEOREM.** A finite sum of terms `cos (t * log (p i))` is Bohr almost periodic, so it returns
arbitrarily close to itself at arbitrarily late times, uniformly in `t`. Here `log (p i)` is an
angular frequency in radians per unit time.

**THEOREM.** The 2-adic solenoid carries one nested tower. Level `k`, for every integer `k`, is a
circle turning `2 ^ k` times per unit time, so each level runs at twice the rate of the one below.
In the adelic picture of the library the line that runs through the tower is the real axis. At
nonnegative integer times, level `-n` is the period-`2 ^ n` clock of `PrimePeriodClocks`.
The first positive integer time when all levels `-n` with `1 ≤ n ≤ N` return is `2 ^ N`.

**BRIDGE** (Bohr hull). For a finite family of distinct primes, the closure of the translates
of the cosine sum is a compact abelian group with one circle per distinct prime frequency.
At time `t` the coordinate on circle `i` is `t * log (p i) / (2π)` modulo one. This identification
is cited here via `DirichletGroup.ordinaryBohrTorusEquiv` in the unvendored file
`BohrProjection.lean` (see `THIRD_PARTY_NOTICES.md`). This module does not prove it.

**BRIDGE** (full solenoid). The solenoid over all primes at once, and its place in the alignment
picture, is not constructed here. Only the one-prime case `p = 2` is.

The proofs use `UnitAddTorus.isNonResonantModZ_iff_linearIndependent_option`,
`NestedTorus.primeLog_independent`, `NestedTorus.independent_layer`, `linearIndependent_option`,
`Fourier.IsBohrAlmostPeriodic.finset_sum`, `IsAlmostPeriodic.exists_mem_almostPeriods_ge`,
`PrimePeriodClocks.first_joint_return`, `ZMod.toAddCircle` and
`Dynamics.dyadicSolenoidEquivAdelic`.
-/

namespace Unification.PrimeTorusBridges

open Submodule
open scoped BigOperators RealInnerProductSpace

noncomputable section

/-- **THEOREM**. Equal real numbers give the same point of the unit circle. -/
private theorem coe_eq_of_eq {x y : ℝ} (h : x = y) :
    ((x : ℝ) : AddCircle (1 : ℝ)) = ((y : ℝ) : AddCircle (1 : ℝ)) := by rw [h]

/-- **THEOREM**. A rational combination of a family scaled by `c` is the same combination of the
family, scaled by `c`. -/
private theorem sum_div {ι : Type*} [Fintype ι] (L v : ι → ℝ) (q : ι → ℚ) (c : ℝ)
    (hv : ∀ j, v j = L j / c) : ∑ j, q j • v j = (∑ j, q j • L j) / c := by
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [hv]
  simp only [Algebra.smul_def, div_eq_mul_inv, mul_assoc]

/-! ### Rational independence and non-resonance of scaled prime clocks -/

/-- **DEFINITION**. The unscaled logarithms `log (p i)`. In the cosine sums these are angular
frequencies in radians per unit time, or `log (p i) / (2π)` turns per unit time. -/
def logFrequencies {ι : Type*} (p : ι → ℕ) : ι → ℝ :=
  fun i => Real.log (p i)

/-- **DEFINITION**. The prime clocks at scale `c`: clock `i` turns `log (p i) / c` times per unit
time. -/
def primeFrequencies {ι : Type*} (p : ι → ℕ) (c : ℝ) : ι → ℝ :=
  fun i => Real.log (p i) / c

/-- **THEOREM**. For a finite family of distinct primes, the scaled frequencies are rationally
independent at every nonzero scale. -/
theorem primeFrequencies_independent {ι : Type*} [Fintype ι] {p : ι → ℕ}
    (hp : Function.Injective p) (hprime : ∀ i, (p i).Prime) {c : ℝ} (hc : c ≠ 0) :
    LinearIndependent ℚ (primeFrequencies p c) := by
  have hlog : LinearIndependent ℚ (logFrequencies p) :=
    NestedTorus.primeLog_independent (fun i => ⟨p i, hprime i⟩)
      (fun a b h => hp (Subtype.ext_iff.mp h))
  rw [Fintype.linearIndependent_iff] at hlog ⊢
  intro g hg i
  have h1 : (∑ j, g j • logFrequencies p j) / c = 0 := by
    rw [← sum_div (logFrequencies p) (primeFrequencies p c) g c (fun j => rfl), hg]
  have h2 := congrArg (fun x : ℝ => x * c) h1
  rw [zero_mul, div_mul_cancel₀ _ hc] at h2
  exact hlog g h2 i

/-- **THEOREM**. If the scale is not a rational combination of the prime logarithms, then the
unit clock is not a rational combination of the scaled prime clocks. -/
theorem one_notMem_span_primeFrequencies {ι : Type*} [Fintype ι] {p : ι → ℕ} {c : ℝ}
    (hc : c ∉ span ℚ (Set.range (logFrequencies p))) :
    (1 : ℝ) ∉ span ℚ (Set.range (primeFrequencies p c)) := by
  intro h
  obtain ⟨q, hq⟩ := (Submodule.mem_span_range_iff_exists_fun ℚ).mp h
  have hc0 : c ≠ 0 := fun h0 => hc (by rw [h0]; exact zero_mem _)
  apply hc
  refine (Submodule.mem_span_range_iff_exists_fun ℚ).mpr ⟨q, ?_⟩
  have h1 : (∑ j, q j • logFrequencies p j) / c = 1 := by
    rw [← sum_div (logFrequencies p) (primeFrequencies p c) q c (fun j => rfl)]
    exact hq
  have h2 := congrArg (fun x : ℝ => x * c) h1
  rw [one_mul, div_mul_cancel₀ _ hc0] at h2
  exact h2

/-- **THEOREM**. For a finite family of distinct primes, the unit clock and the scaled prime
clocks are rationally independent if the scale lies outside the rational span of the prime
logarithms. -/
theorem primeFrequencies_cons_independent {ι : Type*} [Fintype ι] {p : ι → ℕ}
    (hp : Function.Injective p) (hprime : ∀ i, (p i).Prime) {c : ℝ}
    (hc : c ∉ span ℚ (Set.range (logFrequencies p))) :
    LinearIndependent ℚ (Option.elim' (1 : ℝ) (primeFrequencies p c)) := by
  have hc0 : c ≠ 0 := fun h0 => hc (by rw [h0]; exact zero_mem _)
  rw [linearIndependent_option]
  refine ⟨primeFrequencies_independent hp hprime hc0, one_notMem_span_primeFrequencies hc⟩

/-- **THEOREM**. Conversely, for a nonempty family, independence of the unit clock and the scaled
prime clocks forces the scale to lie outside the rational span of the prime logarithms. -/
theorem notMem_span_logFrequencies {ι : Type*} [Fintype ι] [Nonempty ι] {p : ι → ℕ} (c : ℝ)
    (h : LinearIndependent ℚ (Option.elim' (1 : ℝ) (primeFrequencies p c))) :
    c ∉ span ℚ (Set.range (logFrequencies p)) := by
  intro hmem
  obtain ⟨q, hq⟩ := (Submodule.mem_span_range_iff_exists_fun ℚ).mp hmem
  rcases eq_or_ne c 0 with rfl | hc0
  · classical
    have hind : LinearIndependent ℚ (primeFrequencies p 0) := (linearIndependent_option.mp h).1
    have hzero : primeFrequencies p 0 = 0 := funext fun i => by simp [primeFrequencies]
    rw [hzero] at hind
    obtain ⟨i0⟩ := ‹Nonempty ι›
    have := Fintype.linearIndependent_iff.mp hind (Pi.single i0 (1 : ℚ)) (by simp) i0
    simp at this
  · have hsum : ∑ x : Option ι,
          (Option.elim' (1 : ℚ) (fun j => -q j) x) •
            Option.elim' (1 : ℝ) (primeFrequencies p c) x = 0 := by
      rw [Fintype.sum_option]
      simp only [Option.elim'_none, Option.elim'_some, one_smul]
      rw [sum_div (logFrequencies p) (primeFrequencies p c) (fun j => -q j) c (fun j => rfl)]
      simp only [neg_smul, Finset.sum_neg_distrib, hq, neg_div, div_self hc0, add_neg_cancel]
    have := Fintype.linearIndependent_iff.mp h _ hsum none
    simp at this

/-- **THEOREM**. For a nonempty finite family of distinct primes, the unit clock and the prime
clocks at scale `c` are rationally independent exactly when `c` lies outside the rational span of
the prime logarithms. -/
theorem primeFrequencies_cons_independent_iff {ι : Type*} [Fintype ι] [Nonempty ι] {p : ι → ℕ}
    (hp : Function.Injective p) (hprime : ∀ i, (p i).Prime) (c : ℝ) :
    LinearIndependent ℚ (Option.elim' (1 : ℝ) (primeFrequencies p c)) ↔
      c ∉ span ℚ (Set.range (logFrequencies p)) :=
  ⟨notMem_span_logFrequencies c, primeFrequencies_cons_independent hp hprime⟩

/-- **THEOREM**. For a finite family of distinct primes, a scale outside the rational span of
the prime logarithms suffices for non-resonance. For a nonempty family, necessity follows from
`primeFrequencies_cons_independent_iff` and the characterization by adjoining the unit clock. -/
theorem isNonResonantModZ_primeFrequencies {ι : Type*} [Fintype ι] {p : ι → ℕ}
    (hp : Function.Injective p) (hprime : ∀ i, (p i).Prime) {c : ℝ}
    (hc : c ∉ span ℚ (Set.range (logFrequencies p))) :
    UnitAddTorus.IsNonResonantModZ (primeFrequencies p c) :=
  UnitAddTorus.isNonResonantModZ_iff_linearIndependent_option.mpr
    (primeFrequencies_cons_independent hp hprime hc)

/-- **THEOREM**. For a finite family of distinct primes, the logarithm of any prime outside
the family lies outside the rational span of the family's logarithms. -/
theorem log_ne_prime_notMem_span {ι : Type*} [Fintype ι] {p : ι → ℕ}
    (hp : Function.Injective p) (hprime : ∀ i, (p i).Prime) {q : ℕ} (hq : q.Prime)
    (hnew : ∀ i, p i ≠ q) : Real.log q ∉ span ℚ (Set.range (logFrequencies p)) := by
  have hinj : Function.Injective
      (Option.elim' (⟨q, hq⟩ : Nat.Primes) fun i => ⟨p i, hprime i⟩) := by
    intro a b h
    have h' := congrArg (fun x : Nat.Primes => (x : ℕ)) h
    cases a with
    | none =>
        cases b with
        | none => rfl
        | some j =>
            simp only [Option.elim'_none, Option.elim'_some] at h'
            exact absurd h'.symm (hnew j)
    | some i =>
        cases b with
        | none =>
            simp only [Option.elim'_none, Option.elim'_some] at h'
            exact absurd h' (hnew i)
        | some j =>
            simp only [Option.elim'_some] at h'
            exact congrArg some (hp h')
  have h : Real.log (q : ℝ) ∉ span ℚ (Set.range (logFrequencies p)) :=
    (linearIndependent_option.mp
      (NestedTorus.primeLog_independent
        (Option.elim' (⟨q, hq⟩ : Nat.Primes) fun i => ⟨p i, hprime i⟩) hinj)).2
  exact h

/-- **THEOREM**. For a finite family of distinct primes, the clocks are non-resonant at scale
`log q` for any prime `q` outside the family. -/
theorem isNonResonantModZ_primeFrequencies_log_prime {ι : Type*} [Fintype ι] {p : ι → ℕ}
    (hp : Function.Injective p) (hprime : ∀ i, (p i).Prime) {q : ℕ} (hq : q.Prime)
    (hnew : ∀ i, p i ≠ q) :
    UnitAddTorus.IsNonResonantModZ (primeFrequencies p (Real.log q)) :=
  isNonResonantModZ_primeFrequencies hp hprime (log_ne_prime_notMem_span hp hprime hq hnew)

/-! ### The lock lattice and non-resonance -/

/-- **THEOREM**. A family is rationally independent exactly when its lock lattice is zero. -/
theorem linearIndependent_iff_lockLattice {ι : Type*} [Fintype ι] {ω : ι → ℝ} :
    LinearIndependent ℚ ω ↔ NestedTorus.lockLattice ω = ⊥ := by
  constructor
  · intro h
    exact (NestedTorus.independent_layer h).1
  · intro h
    have hker : LinearMap.ker (Fintype.linearCombination ℤ ω) = ⊥ := by
      rw [← NestedTorus.lockLattice]
      exact h
    have hZ : LinearIndependent ℤ ω :=
      linearIndependent_iff_injective_fintypeLinearCombination.mpr (LinearMap.ker_eq_bot.mp hker)
    exact (LinearIndependent.iff_fractionRing ℤ ℚ).mp hZ

/-- **THEOREM**. Non-resonance of `θ` is exactly the vanishing of the lock lattice of `θ` with a
unit clock adjoined. An integer lock of the unit clock and `θ` is a pair `(m, γ)` with
`m + ∑ γ i * θ i = 0`; non-resonance says the only such pair is zero. -/
theorem isNonResonantModZ_iff_lockLattice_cons_one {ι : Type*} [Fintype ι] {θ : ι → ℝ} :
    UnitAddTorus.IsNonResonantModZ θ ↔
      NestedTorus.lockLattice (Option.elim' (1 : ℝ) θ) = ⊥ := by
  rw [UnitAddTorus.isNonResonantModZ_iff_linearIndependent_option, linearIndependent_iff_lockLattice]

/-- **THEOREM**. A non-resonant family has no integer lock among its own entries. -/
theorem lockLattice_eq_bot_of_isNonResonantModZ {ι : Type*} [Fintype ι] {θ : ι → ℝ}
    (h : UnitAddTorus.IsNonResonantModZ θ) : NestedTorus.lockLattice θ = ⊥ :=
  linearIndependent_iff_lockLattice.mp
    (show LinearIndependent ℚ θ from
      (linearIndependent_option.mp
        (UnitAddTorus.isNonResonantModZ_iff_linearIndependent_option.mp h)).1)

/-- **THEOREM**. For a finite family of distinct primes, the clocks have no nonzero integer
lock at any nonzero scale. -/
theorem lockLattice_primeFrequencies {ι : Type*} [Fintype ι] {p : ι → ℕ}
    (hp : Function.Injective p) (hprime : ∀ i, (p i).Prime) {c : ℝ} (hc : c ≠ 0) :
    NestedTorus.lockLattice (primeFrequencies p c) = ⊥ :=
  linearIndependent_iff_lockLattice.mp (primeFrequencies_independent hp hprime hc)

/-- **DEFINITION**. A single clock of half a turn per unit time. -/
def halfFrequency : Fin 1 → ℝ :=
  fun _ => 1 / 2

/-- **THEOREM**. A zero lock lattice on its own does not give non-resonance. The half-turn clock
has no integer lock, yet two of its turns make one whole turn. -/
theorem lockLattice_halfFrequency :
    NestedTorus.lockLattice halfFrequency = ⊥ ∧ ¬ UnitAddTorus.IsNonResonantModZ halfFrequency := by
  constructor
  · refine linearIndependent_iff_lockLattice.mp
      (show LinearIndependent ℚ halfFrequency from
        linearIndependent_unique_iff.mpr (show halfFrequency default ≠ 0 by simp [halfFrequency]))
  · intro h
    have h2 := h (fun _ => (2 : ℤ)) (by
      intro he
      have := congrFun he 0
      norm_num at this) 1 (by simp [halfFrequency])
    exact h2

/-! ### Almost-periodic return of the prime clocks -/

/-- **THEOREM**. The library's Bohr almost periodicity on seminormed groups implies its Bohr
almost periodicity in metric spaces for functions on the real line. -/
theorem isAlmostPeriodic_of_isBohrAlmostPeriodic {F : Type*} [SeminormedAddCommGroup F]
    {f : ℝ → F} (hf : Fourier.IsBohrAlmostPeriodic f) : IsAlmostPeriodic f := by
  refine ⟨hf.continuous, fun ε hε => ?_⟩
  obtain ⟨R, hR0, hR⟩ := (hf.2 (ε / 2) (by positivity)).exists_pos
  refine ⟨2 * R, by positivity, fun α => ?_⟩
  obtain ⟨τ, hτ, hτB⟩ := hR (α + R)
  rw [Metric.mem_ball, dist_eq_norm, Real.norm_eq_abs, abs_lt] at hτB
  refine ⟨τ, ?_, le_of_lt (by linarith), le_of_lt (by linarith)⟩
  intro t
  rw [dist_eq_norm]
  exact (hτ t).le.trans (by linarith)

/-- **THEOREM**. A finite sum of rotating terms of a frequency family is Bohr almost periodic. -/
theorem isAlmostPeriodic_expSum {ι : Type*} (s : Finset ι) (a : ι → ℂ) (ω : ι → ℝ) :
    IsAlmostPeriodic fun t : ℝ => ∑ i ∈ s, a i * Complex.exp (Complex.I * (t * ω i)) := by
  refine isAlmostPeriodic_of_isBohrAlmostPeriodic
    ((Fourier.isBohrAlmostPeriodic_finset_sum_cexp s a fun i => ω i / (2 * Real.pi)).congr ?_)
  intro t
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [RCLike.inner_apply, starRingEnd_apply, star_trivial]
  congr 1
  have hpi : (2 : ℂ) * (Real.pi : ℂ) ≠ 0 :=
    mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
  push_cast
  field_simp

/-- **THEOREM**. A finite sum of cosines of a frequency family is Bohr almost periodic. -/
theorem isAlmostPeriodic_cosSum {ι : Type*} (s : Finset ι) (ω : ι → ℝ) :
    IsAlmostPeriodic fun t : ℝ => ∑ i ∈ s, Real.cos (t * ω i) :=
  isAlmostPeriodic_of_isBohrAlmostPeriodic
    ((Fourier.IsBohrAlmostPeriodic.finset_sum s (f := fun i t => Real.cos (t * ω i))
      fun i _ => (Fourier.isBohrAlmostPeriodic_cos_mul (ω i)).congr fun t => by rw [mul_comm]))

/-- **THEOREM**. A finite sum of terms `cos (t * log (p i))` with angles in radians is Bohr
almost periodic for any natural numbers `p i`. -/
theorem isAlmostPeriodic_primeCosSum {ι : Type*} (s : Finset ι) (p : ι → ℕ) :
    IsAlmostPeriodic fun t : ℝ => ∑ i ∈ s, Real.cos (t * Real.log (p i)) :=
  isAlmostPeriodic_cosSum s (logFrequencies p)

/-- **THEOREM** (almost-periodic return). For every `ε > 0` and lower bound `M`, some shift
`τ ≥ M` changes the finite sum of `cos (t * log (p i))` by at most `ε` for every `t`. The angles
are in radians. -/
theorem exists_return_primeCosSum {ι : Type*} (s : Finset ι) (p : ι → ℕ) {ε : ℝ} (hε : 0 < ε)
    (M : ℝ) :
    ∃ τ ≥ M, ∀ t : ℝ,
      |∑ i ∈ s, Real.cos ((t + τ) * Real.log (p i)) - ∑ i ∈ s, Real.cos (t * Real.log (p i))| ≤ ε := by
  obtain ⟨τ, hτ, hmem⟩ :=
    (isAlmostPeriodic_primeCosSum s p).exists_mem_almostPeriods_ge hε M
  exact ⟨τ, hτ, fun t => by simpa [Real.dist_eq] using hmem t⟩

/-! ### The 2-solenoid as one nested prime tower -/

/-- **DEFINITION**. The nested prime tower for `p = 2`. Level `k`, for every integer `k`, is a
circle turning `2 ^ k` times per unit time, so each level runs at twice the rate of the one below. -/
def twoTower (t : ℝ) : ℤ → AddCircle (1 : ℝ) :=
  NestedTorus.flow (fun k => (2 : ℝ) ^ k) t

/-- **THEOREM**. The phase read at level `k` after time `t` is `t * 2 ^ k` turns. -/
theorem twoTower_apply (t : ℝ) (k : ℤ) :
    twoTower t k = ((t * (2 : ℝ) ^ k : ℝ) : AddCircle (1 : ℝ)) := rfl

/-- **THEOREM**. The tower is a point of the inverse limit of doubling circles: each level is
double the one below, for all integers `k`. -/
theorem twoTower_mem_dyadicSolenoid (t : ℝ) : twoTower t ∈ Dynamics.dyadicSolenoid := by
  show ∀ k : ℤ, twoTower t (k + 1) = 2 • twoTower t k
  intro k
  simp only [twoTower_apply, ← QuotientAddGroup.mk_nsmul, nsmul_eq_mul]
  refine coe_eq_of_eq ?_
  push_cast
  rw [zpow_add_one₀ (by norm_num : (2 : ℝ) ≠ 0)]
  ring

/-- **DEFINITION**. The line wound through the 2-adic tower: time `t` read as a point of the
solenoid. -/
def woundLine (t : ℝ) : Dynamics.dyadicSolenoid :=
  ⟨twoTower t, twoTower_mem_dyadicSolenoid t⟩

/-- **THEOREM**. In the adelic picture of the library, `(ℝ × ℚ₂) / ℤ[1/2]`, the wound line is the
real axis: the tower's own time parameter runs along `ℝ × {0}`. -/
theorem dyadicSolenoidEquivAdelic_woundLine (t : ℝ) :
    Dynamics.dyadicSolenoidEquivAdelic (woundLine t) = QuotientAddGroup.mk (t, (0 : ℚ_[2])) := by
  have key : ∀ k : ℤ,
      (Dynamics.dyadicSolenoidEquivAdelicInt.symm (QuotientAddGroup.mk (t, (0 : ℤ_[2])))).1 k =
        twoTower t k := by
    intro k
    rw [twoTower_apply]
    cases k with
    | ofNat n =>
        have h := Dynamics.dyadicSolenoidEquivAdelicInt_symm_mk_apply_nat t 0 n
        rw [show Int.ofNat n = ((n : ℕ) : ℤ) from rfl]
        refine h.trans (coe_eq_of_eq ?_)
        rw [zpow_natCast]
        ring
    | negSucc n =>
        have h := Dynamics.dyadicSolenoidEquivAdelicInt_symm_mk_apply_neg_nat t 0 (n + 1)
        rw [Int.negSucc_eq]
        refine h.trans (coe_eq_of_eq ?_)
        simp only [map_zero, ZMod.val_zero, Nat.cast_zero, sub_zero]
        rw [zpow_neg, zpow_add_one₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_natCast, ← pow_succ,
          div_eq_mul_inv]
  have h : Dynamics.dyadicSolenoidEquivAdelic.symm (QuotientAddGroup.mk (t, (0 : ℚ_[2]))) =
      Dynamics.dyadicSolenoidEquivAdelicInt.symm (QuotientAddGroup.mk (t, (0 : ℤ_[2]))) :=
    Dynamics.dyadicSolenoidEquivAdelic_symm_mk_padicInt t 0
  have hs : Dynamics.dyadicSolenoidEquivAdelic.symm (QuotientAddGroup.mk (t, (0 : ℚ_[2]))) =
      woundLine t := by
    rw [h]
    apply Subtype.ext
    funext k
    exact key k
  rw [← hs, Dynamics.dyadicSolenoidEquivAdelic.apply_symm_apply]

/-- **THEOREM**. The wound line is additive in time. -/
theorem woundLine_add (s t : ℝ) : woundLine (s + t) = woundLine s + woundLine t := by
  apply Subtype.ext
  funext k
  show twoTower (s + t) k = twoTower s k + twoTower t k
  rw [twoTower_apply, twoTower_apply, twoTower_apply, ← AddCircle.coe_add]
  exact coe_eq_of_eq (by ring)

/-- **THEOREM**. Doubling on the solenoid is twice the speed along the wound line. -/
theorem dyadicSolenoidShift_woundLine (t : ℝ) :
    Dynamics.dyadicSolenoidShift (woundLine t) = woundLine (2 * t) := by
  apply Subtype.ext
  funext k
  show twoTower t (k + 1) = twoTower (2 * t) k
  rw [twoTower_apply, twoTower_apply]
  refine coe_eq_of_eq ?_
  rw [zpow_add_one₀ (by norm_num : (2 : ℝ) ≠ 0)]
  ring

/-- **THEOREM**. The bottom circle reads the time on the wound line. -/
theorem dyadicSolenoidProj_woundLine (t : ℝ) :
    Dynamics.dyadicSolenoidProj (woundLine t) = ((t : ℝ) : AddCircle (1 : ℝ)) := by
  simp [woundLine, twoTower_apply]

/-- **THEOREM**. The least common multiple of the powers `2 ^ n` for `1 ≤ n ≤ N` is `2 ^ N`. -/
private theorem lcm_powers_two (N : ℕ) : (Finset.Icc 1 N).lcm (fun n : ℕ => 2 ^ n) = 2 ^ N := by
  induction N with
  | zero => simp
  | succ N ih =>
      have hIcc : Finset.Icc 1 (N + 1) = insert (N + 1) (Finset.Icc 1 N) := by
        ext n
        simp only [Finset.mem_Icc, Finset.mem_insert]
        omega
      classical
      rw [hIcc, Finset.lcm_insert, ih]
      exact Nat.lcm_eq_left (pow_dvd_pow 2 (Nat.le_succ N))

/-- **THEOREM**. At nonnegative integer times, level `-n` of the tower is the residue clock of
period `2 ^ n`. The map `ZMod.toAddCircle` reads the class of `t` as `t / 2 ^ n` turns modulo one. -/
theorem twoTower_toAddCircle (n : ℕ) (t : ℕ) :
    twoTower (t : ℝ) (-(n : ℤ)) = ZMod.toAddCircle (t : ZMod (2 ^ n)) := by
  rw [twoTower_apply, ZMod.toAddCircle_natCast]
  refine coe_eq_of_eq ?_
  rw [zpow_neg, zpow_natCast, div_eq_mul_inv, Nat.cast_pow, Nat.cast_ofNat]

/-- **THEOREM**. The clocks of periods `2 ^ n` for `1 ≤ n ≤ N` first return together at the
positive integer time `2 ^ N`. For `N = 0` the empty family returns at time `1`. For `N ≥ 1` the
return time is the longest period, and for `N ≥ 2` it is strictly less than the product of the
periods. -/
theorem twoTower_first_return (N : ℕ) :
    (∀ n ∈ Finset.Icc 1 N, twoTower ((2 ^ N : ℕ) : ℝ) (-(n : ℤ)) = 0) ∧
      ∀ T : ℕ, 0 < T → T < 2 ^ N → ∃ n ∈ Finset.Icc 1 N, twoTower (T : ℝ) (-(n : ℤ)) ≠ 0 := by
  classical
  have hpos : ∀ n ∈ Finset.Icc 1 N, 0 < 2 ^ n := fun n _ => pow_pos two_pos n
  obtain ⟨_, hret, hfirst⟩ := PrimePeriodClocks.first_joint_return (Finset.Icc 1 N)
    (fun n => 2 ^ n) hpos
  rw [lcm_powers_two] at hret hfirst
  constructor
  · intro n hn
    rw [twoTower_toAddCircle n (2 ^ N)]
    show ZMod.toAddCircle
      (PrimePeriodClocks.diagonalClock (Finset.Icc 1 N) (fun n => 2 ^ n) (2 ^ N) ⟨n, hn⟩) = 0
    rw [hret ⟨n, hn⟩, map_zero]
  · intro T hT0 hT1
    obtain ⟨i, hi⟩ := hfirst T hT0 hT1
    refine ⟨i.1, i.2, ?_⟩
    rw [twoTower_toAddCircle i.1 T]
    intro h
    apply hi
    show ((T : ℕ) : ZMod (2 ^ i.1)) = 0
    exact ZMod.toAddCircle_eq_zero.mp h

end

end Unification.PrimeTorusBridges
