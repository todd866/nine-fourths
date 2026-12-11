import Mathlib.Tactic
import Mathlib.Algebra.GCDMonoid.FinsetLemmas
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.ZMod.QuotientRing
import Mathlib.Dynamics.PeriodicPts.Lemmas
import Mathlib.GroupTheory.GroupAction.Quotient
import Mathlib.GroupTheory.OrderOfElement

/-!
# Finite permutation orbits and their prime-power decomposition

For a permutation of a finite set, each orbit is a cycle and each forward-invariant subset
is the union of the orbits of its states.

**THEOREM**. Every orbit of a permutation of a finite set is a clock: the orbit of `x` has some
size `n > 0`, `(σ ^ n) x = x`, and the orbit is in bijection with `ZMod n` with `σ` acting as
`+1`.

**THEOREM**. The clock `ZMod n` (`n ≠ 0`) stepped by `+1` is isomorphic, as a set with a step,
to the product of `ZMod (p ^ v_p(n))` over the primes dividing `n`, with every component
stepped by `+1`. The multiset of these prime powers multiplies to `n` and determines `n`.

**THEOREM**. On `ZMod a × ZMod b`, for `0 < a` and `0 < b`, the joint step `(x, y) ↦ (x + 1, y + 1)`
has every orbit of size `lcm a b` and exactly `gcd a b` orbits. Each orbit has cardinality
`(a * b) / gcd a b`. The joint step is one orbit if and only if `gcd a b = 1`.

**THEOREM**. A finite family of clocks of positive lengths has one joint orbit exactly when the
lengths are pairwise coprime, equivalently when no prime divides the lengths at distinct indices.
The empty family has one state, the empty tuple.

**BRIDGE** (Chinese remainder theorem). Coprime moduli split a clock into a product of clocks.
The ring form used below is `ZMod.equivPi`, built from `ZMod.prodEquivPi`. The two-factor form is
`ZMod.chineseRemainder`.

**BRIDGE** (recurrence). For a measure-preserving map on a finite measure space, almost every
point of a measurable set returns to that set. For a permutation of a finite set, each state
returns to the same state after a positive number of steps.

**BRIDGE** (bit reset). Resetting an unbiased bit in contact with a heat bath at temperature
`T` dissipates at least `k_B T log 2` of heat under the usual isothermal reset assumptions.
The permutation describes the state update. Its heat dissipation depends on the implementation.

## REPORT

The orbit clock is the minimal period of `σ` at `x`, including fixed points of length `1`.
`Equiv.Perm.cycleType` omits `1`-cycles, so it is not the length of every orbit. The return time
on a clock is `addOrderOf (1 : ZMod n) = n` via `ZMod.addOrderOf_one` and
`addOrderOf_dvd_iff_nsmul_eq_zero`. The product decomposition is `ZMod.equivPi`; the proved
content is that this bijection intertwines `+1` with componentwise `+1`, and that the multiset
of prime powers `p ^ v_p(n)` is injective on nonzero `n`.

`n ≠ 0` is required: `ZMod 0 = ℤ` is not a finite clock, and `ZMod.equivPi` assumes `n ≠ 0`.
The product of the empty multiset is `1`, not `0`. `0 < a`, `0 < b` and `∀ i, 0 < n i` are
required for the counting identities. If a length is `0`, the state space is infinite,
`Nat.card` is `0`, and `lcm = prod = 0` does not decide transitivity or coprimality: `lcm 0 2 = 0`
and `0 * 2 = 0`, but `0` and `2` are not coprime and `ℤ × ZMod 2` is not one orbit. With a zero
length the cancellation `orbitCount * lcm = card` does not determine `orbitCount`.

The pairwise identity `Nat.Coprime.lcm_eq_mul` is the two-factor case of `Finset.lcm_eq_prod`.
The orbit count for two clocks is `Nat.gcd_mul_lcm`: `gcd * lcm = a * b`, and the state space
has cardinality `a * b`, so the number of orbits of size `lcm` is `gcd`.
-/

namespace Unification.ReversibleRoots

open Function MulAction

noncomputable section

variable {X : Type*} [Finite X]

/-! ### Orbits of a reversible step -/

/-- **DEFINITION**. The orbit of `x` under the reversible step `σ`. -/
def orbitOf (σ : Equiv.Perm X) (x : X) : Set X :=
  MulAction.orbit (Subgroup.zpowers σ) x

/-- **THEOREM**. For a permutation of a finite set, a state is in the orbit of `x` exactly when
a nonnegative power of the permutation carries `x` to that state. -/
theorem mem_orbitOf_iff (σ : Equiv.Perm X) (x y : X) :
    y ∈ orbitOf σ x ↔ ∃ k : ℕ, (σ ^ k) x = y := by
  constructor
  · intro hy
    obtain ⟨g, hg⟩ := mem_orbit_iff.mp hy
    have hgz := g.2
    rw [← mem_powers_iff_mem_zpowers (x := σ), Submonoid.mem_powers_iff (↑g) σ] at hgz
    obtain ⟨k, hk⟩ := hgz
    refine ⟨k, ?_⟩
    have hg' : (g : Equiv.Perm X) x = y := by
      simpa [Subgroup.smul_def, Equiv.Perm.smul_def] using hg
    rw [← hk] at hg'
    exact hg'
  · rintro ⟨k, hk⟩
    have hmem : (σ ^ k : Equiv.Perm X) ∈ Subgroup.zpowers σ :=
      (mem_powers_iff_mem_zpowers (x := σ) (y := σ ^ k)).mp
        ((Submonoid.mem_powers_iff (σ ^ k) σ).mpr ⟨k, rfl⟩)
    exact mem_orbit_iff.mpr ⟨⟨σ ^ k, hmem⟩, hk⟩

/-- **THEOREM**. Membership in an orbit is transitive. -/
theorem orbitOf_trans (σ : Equiv.Perm X) {x y z : X} (hy : y ∈ orbitOf σ x)
    (hz : z ∈ orbitOf σ y) : z ∈ orbitOf σ x := by
  obtain ⟨a, ha⟩ := (mem_orbitOf_iff σ x y).mp hy
  obtain ⟨b, hb⟩ := (mem_orbitOf_iff σ y z).mp hz
  refine (mem_orbitOf_iff σ x z).mpr ⟨a + b, ?_⟩
  rw [Nat.add_comm, pow_add, Equiv.Perm.mul_apply, ha, hb]

/-- **THEOREM**. On a finite set, the inverse of a natural power of a permutation is a natural power. -/
theorem perm_inverse_pow (σ : Equiv.Perm X) (a : ℕ) : ∃ b : ℕ, (σ ^ b) * (σ ^ a) = 1 := by
  have hN : 1 ≤ orderOf σ := orderOf_pos σ
  refine ⟨a * (orderOf σ - 1), ?_⟩
  calc
    (σ ^ (a * (orderOf σ - 1))) * (σ ^ a) = σ ^ (a * (orderOf σ - 1) + a) := (pow_add _ _ _).symm
    _ = σ ^ (a * orderOf σ) := by
      congr 1
      rw [Nat.mul_sub, mul_one]
      exact Nat.sub_add_cancel (by simpa using Nat.mul_le_mul_left a hN)
    _ = 1 := by rw [Nat.mul_comm, pow_mul, pow_orderOf_eq_one, one_pow]

/-- **THEOREM**. The inverse exponent can be chosen positive, even for the identity permutation. -/
theorem exists_pos_inverse_pow (σ : Equiv.Perm X) (a : ℕ) :
    ∃ b : ℕ, 0 < b ∧ (σ ^ b) * (σ ^ a) = 1 := by
  obtain ⟨b, hb⟩ := perm_inverse_pow σ a
  exact ⟨orderOf σ + b, Nat.add_pos_left (orderOf_pos σ) b, by
    rw [pow_add, pow_orderOf_eq_one, one_mul, hb]⟩

/-- **THEOREM**. Orbit membership is symmetric. -/
theorem orbitOf_symm (σ : Equiv.Perm X) {x y : X} (hy : y ∈ orbitOf σ x) : x ∈ orbitOf σ y := by
  obtain ⟨a, rfl⟩ := (mem_orbitOf_iff σ x y).mp hy
  obtain ⟨b, hb⟩ := perm_inverse_pow σ a
  refine (mem_orbitOf_iff σ _ x).mpr ⟨b, ?_⟩
  rw [← Equiv.Perm.mul_apply, hb, Equiv.Perm.one_apply]

/-- **THEOREM**. A state in the orbit of `x` has the same orbit as `x`. -/
theorem orbitOf_eq_of_mem (σ : Equiv.Perm X) {x y : X} (hy : y ∈ orbitOf σ x) :
    orbitOf σ y = orbitOf σ x :=
  Set.eq_of_subset_of_subset
    (fun _ hz => orbitOf_trans σ hy hz)
    (fun _ hz => orbitOf_trans σ (orbitOf_symm σ hy) hz)

/-- **THEOREM**. Two orbits are equal or disjoint. -/
theorem orbitOf_eq_or_disjoint (σ : Equiv.Perm X) (x y : X) :
    orbitOf σ x = orbitOf σ y ∨ Disjoint (orbitOf σ x) (orbitOf σ y) := by
  rcases Set.eq_empty_or_nonempty (orbitOf σ x ∩ orbitOf σ y) with h | h
  · refine Or.inr ?_
    rw [Set.disjoint_iff]
    rwa [Set.subset_empty_iff]
  · left
    rw [Set.inter_nonempty] at h
    obtain ⟨z, hz1, hz2⟩ := h
    rw [← orbitOf_eq_of_mem σ hz1, orbitOf_eq_of_mem σ hz2]

/-- **THEOREM**. The orbits cover the state space, and any two orbits are equal or disjoint. -/
theorem orbits_partition (σ : Equiv.Perm X) :
    (⋃ x : X, orbitOf σ x) = Set.univ ∧
      ∀ x y : X, orbitOf σ x = orbitOf σ y ∨ Disjoint (orbitOf σ x) (orbitOf σ y) := by
  refine ⟨Set.eq_univ_of_univ_subset ?_, orbitOf_eq_or_disjoint σ⟩
  intro x _
  exact Set.mem_iUnion.mpr ⟨x, mem_orbit_self x⟩

/-- **THEOREM**. For a permutation of a finite set, each forward-invariant subset is the union
of the orbits of its states. -/
theorem eq_iUnion_orbitOf_of_mapsTo (σ : Equiv.Perm X) (s : Set X) (hs : Set.MapsTo σ s s) :
    s = ⋃ x ∈ s, orbitOf σ x := by
  ext y
  simp only [Set.mem_iUnion]
  constructor
  · intro hy
    exact ⟨y, hy, mem_orbit_self y⟩
  · rintro ⟨x, hx, hxy⟩
    obtain ⟨k, rfl⟩ := (mem_orbitOf_iff σ x y).mp hxy
    simpa only [Equiv.Perm.coe_pow] using hs.iterate k hx

/-! ### Every orbit is a clock -/

/-- **THEOREM**. Every state on a finite set returns to itself under a positive power of a
permutation. -/
theorem reversible_return (σ : Equiv.Perm X) (x : X) : ∃ n, 0 < n ∧ (σ ^ n) x = x :=
  ⟨orderOf σ, orderOf_pos σ, by rw [pow_orderOf_eq_one, Equiv.Perm.one_apply]⟩

/-- **DEFINITION**. The least positive return time of `x`, or zero if there is no positive return. -/
def cycleLen (σ : Equiv.Perm X) (x : X) : ℕ :=
  minimalPeriod σ x

omit [Finite X] in
/-- **THEOREM**. Periodicity of a permutation at `x` is return of `x` under that power. -/
theorem isPeriodicPt_iff (σ : Equiv.Perm X) (x : X) (k : ℕ) :
    Function.IsPeriodicPt σ k x ↔ (σ ^ k) x = x := by
  simp only [Function.IsPeriodicPt, Function.IsFixedPt]
  rw [Equiv.Perm.coe_pow]

/-- **THEOREM**. On a finite state space, every cycle length is positive. -/
theorem cycleLen_pos (σ : Equiv.Perm X) (x : X) : 0 < cycleLen σ x :=
  minimalPeriod_pos_iff_mem_periodicPts.mpr
    (mem_periodicPts.mpr ⟨orderOf σ, orderOf_pos σ, (isPeriodicPt_iff σ x _).mpr
      (by rw [pow_orderOf_eq_one, Equiv.Perm.one_apply])⟩)

omit [Finite X] in
/-- **THEOREM**. A power fixes a later point of the orbit exactly when it fixes the start. -/
theorem pow_apply_iterate_eq_self_iff (σ : Equiv.Perm X) (x : X) (m k : ℕ) :
    (σ ^ k) ((σ ^ m) x) = (σ ^ m) x ↔ (σ ^ k) x = x := by
  rw [← Equiv.Perm.mul_apply, pow_mul_comm, Equiv.Perm.mul_apply]
  exact EquivLike.apply_eq_iff_eq (f := (σ ^ m)) (x := (σ ^ k) x) (y := x)

omit [Finite X] in
/-- **THEOREM**. `(σ ^ k) x = x` exactly when the cycle length divides `k`. -/
theorem pow_eq_self_iff (σ : Equiv.Perm X) (x : X) (k : ℕ) :
    (σ ^ k) x = x ↔ cycleLen σ x ∣ k := by
  rw [← isPeriodicPt_iff]
  constructor
  · exact fun hk => hk.minimalPeriod_dvd
  · intro hk
    obtain ⟨m, rfl⟩ := hk
    exact (isPeriodicPt_minimalPeriod σ x).mul_const m

/-- **DEFINITION**. The clock of an orbit: tick `k` is the state `(σ ^ k) x`. -/
def clockMap (σ : Equiv.Perm X) (x : X) : ZMod (cycleLen σ x) → X :=
  fun k => (σ ^ k.val) x

omit [Finite X] in
/-- **THEOREM**. The clock reading of a natural number is the state after that many steps. -/
theorem clockMap_natCast (σ : Equiv.Perm X) (x : X) (m : ℕ) :
    clockMap σ x (m : ZMod (cycleLen σ x)) = (σ ^ m) x := by
  have hval : ((m : ZMod (cycleLen σ x)).val) = m % cycleLen σ x := ZMod.val_natCast _ _
  have hsplit : (σ ^ m) x = (σ ^ (cycleLen σ x * (m / cycleLen σ x) + m % cycleLen σ x)) x := by
    congr 2
    exact (Nat.div_add_mod m (cycleLen σ x)).symm
  rw [clockMap, hval, hsplit, pow_add, Equiv.Perm.mul_apply]
  symm
  refine (pow_apply_iterate_eq_self_iff σ x (m % cycleLen σ x)
    (cycleLen σ x * (m / cycleLen σ x))).mpr ?_
  exact (pow_eq_self_iff σ x _).mpr (dvd_mul_right _ _)

/-- **THEOREM**. Every clock tick lands in the orbit. -/
theorem clockMap_mem_orbitOf (σ : Equiv.Perm X) (x : X) (k : ZMod (cycleLen σ x)) :
    clockMap σ x k ∈ orbitOf σ x :=
  (mem_orbitOf_iff σ x _).mpr ⟨k.val, rfl⟩

/-- **THEOREM**. On a finite state space, advancing the clock by one tick applies `σ`. -/
theorem clockMap_succ (σ : Equiv.Perm X) (x : X) (k : ZMod (cycleLen σ x)) :
    clockMap σ x (k + 1) = σ (clockMap σ x k) := by
  have hN : NeZero (cycleLen σ x) := ⟨(cycleLen_pos σ x).ne'⟩
  have h : ((k.val + 1 : ℕ) : ZMod (cycleLen σ x)) = k + 1 := by
    rw [Nat.cast_add, Nat.cast_one, ZMod.natCast_zmod_val]
  rw [← h, clockMap_natCast, clockMap, pow_succ', Equiv.Perm.mul_apply]

/-- **THEOREM**. Clock ticks with the same image and ordered representatives are equal. -/
private theorem clockMap_eq_of_val_le (σ : Equiv.Perm X) (x : X) (a b : ZMod (cycleLen σ x))
    (hab : clockMap σ x a = clockMap σ x b) (h : a.val ≤ b.val) : a = b := by
  have hN : NeZero (cycleLen σ x) := ⟨(cycleLen_pos σ x).ne'⟩
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le h
  have hdlt : d < cycleLen σ x :=
    calc
      d ≤ a.val + d := Nat.le_add_left d a.val
      _ = b.val := hd.symm
      _ < cycleLen σ x := ZMod.val_lt b
  have hret : (σ ^ d) x = x := by
    apply (pow_apply_iterate_eq_self_iff σ x a.val d).mp
    rw [← Equiv.Perm.mul_apply, ← pow_add, Nat.add_comm, ← hd]
    exact hab.symm
  have hdvd := (pow_eq_self_iff σ x d).mp hret
  have hd0 : d = 0 := Nat.eq_zero_of_dvd_of_lt hdvd hdlt
  apply ZMod.val_injective
  rw [hd, hd0, add_zero]

/-- **THEOREM**. On a finite state space, the clock map is injective. -/
theorem clockMap_injective (σ : Equiv.Perm X) (x : X) : Function.Injective (clockMap σ x) := by
  intro a b hab
  rcases le_total a.val b.val with h | h
  · exact clockMap_eq_of_val_le σ x a b hab h
  · exact (clockMap_eq_of_val_le σ x b a hab.symm h).symm

/-- **THEOREM**. On a finite state space, the range of the clock map is the orbit of `x`. -/
theorem range_clockMap (σ : Equiv.Perm X) (x : X) :
    Set.range (clockMap σ x) = orbitOf σ x := by
  ext y
  rw [Set.mem_range, mem_orbitOf_iff]
  constructor
  · rintro ⟨k, rfl⟩
    exact ⟨k.val, rfl⟩
  · rintro ⟨k, rfl⟩
    exact ⟨(k : ZMod (cycleLen σ x)), clockMap_natCast σ x k⟩

/-- **DEFINITION**. The orbit of `x` as the clock `ZMod (cycleLen σ x)`. -/
def orbitClock (σ : Equiv.Perm X) (x : X) : ZMod (cycleLen σ x) ≃ (orbitOf σ x : Set X) :=
  Equiv.ofBijective (fun k => ⟨clockMap σ x k, clockMap_mem_orbitOf σ x k⟩)
    ⟨fun a b h => clockMap_injective σ x (congrArg Subtype.val h), fun y => by
      have hy : (y : X) ∈ Set.range (clockMap σ x) := by
        rw [range_clockMap]
        exact y.property
      obtain ⟨k, hk⟩ := hy
      exact ⟨k, Subtype.ext hk⟩⟩

/-- **THEOREM**. The orbit clock sends a tick to the state after that many steps. -/
theorem orbitClock_apply (σ : Equiv.Perm X) (x : X) (k : ZMod (cycleLen σ x)) :
    (orbitClock σ x k : X) = (σ ^ k.val) x :=
  rfl

/-- **THEOREM**. Tick `0` is the starting state. -/
theorem orbitClock_zero (σ : Equiv.Perm X) (x : X) : (orbitClock σ x 0 : X) = x := by
  rw [orbitClock_apply]
  have : (0 : ZMod (cycleLen σ x)).val = 0 := ZMod.val_zero
  rw [this, pow_zero, Equiv.Perm.one_apply]

/-- **THEOREM**. The orbit clock intertwines `+1` with `σ`. -/
theorem orbitClock_succ (σ : Equiv.Perm X) (x : X) (k : ZMod (cycleLen σ x)) :
    (orbitClock σ x (k + 1) : X) = σ (orbitClock σ x k) :=
  clockMap_succ σ x k

/-- **THEOREM**. On a finite type, `ncard` agrees with `Nat.card`. -/
theorem ncard_eq_natCard {α : Type*} [Finite α] (s : Set α) : s.ncard = Nat.card s := by
  have : Fintype s := Fintype.ofFinite _
  rw [Set.ncard_eq_toFinset_card', Set.toFinset_card, Nat.card_eq_fintype_card]

/-- **THEOREM**. A positive clock has `n` states. -/
theorem natCard_ZMod (n : ℕ) [NeZero n] : Nat.card (ZMod n) = n := by
  exact Nat.card_eq_fintype_card.trans (ZMod.card n)

/-- **THEOREM**. An orbit has as many states as its cycle length. -/
theorem card_orbitOf (σ : Equiv.Perm X) (x : X) : (orbitOf σ x).ncard = cycleLen σ x := by
  have hN : NeZero (cycleLen σ x) := ⟨(cycleLen_pos σ x).ne'⟩
  rw [ncard_eq_natCard, Nat.card_congr (orbitClock σ x).symm, natCard_ZMod]

/-- **THEOREM**. Every orbit of a reversible step on a finite state space is a clock. -/
theorem reversible_orbits_are_cycles (σ : Equiv.Perm X) (x : X) :
    0 < cycleLen σ x ∧ (σ ^ cycleLen σ x) x = x ∧ (orbitOf σ x).ncard = cycleLen σ x ∧
      ∃ e : ZMod (cycleLen σ x) ≃ (orbitOf σ x : Set X),
        (∀ k, (e (k + 1) : X) = σ (e k)) ∧ (e 0 : X) = x :=
  ⟨cycleLen_pos σ x, (pow_eq_self_iff σ x _).mpr (dvd_refl _), card_orbitOf σ x,
    ⟨orbitClock σ x, orbitClock_succ σ x, orbitClock_zero σ x⟩⟩

omit [Finite X] in
/-- **THEOREM**. If the return times are exactly the multiples of `n`, the cycle length is `n`. -/
theorem cycleLen_eq_of_return_iff (σ : Equiv.Perm X) (x : X) (n : ℕ)
    (h : ∀ k : ℕ, (σ ^ k) x = x ↔ n ∣ k) : cycleLen σ x = n :=
  Nat.dvd_antisymm ((pow_eq_self_iff σ x n).mp ((h n).mpr (dvd_refl n)))
    (by rw [← h (cycleLen σ x)]; exact (pow_eq_self_iff σ x _).mpr (dvd_refl _))

/-! ### Counting orbits -/

/-- **DEFINITION**. The `Nat.card` of the orbit quotient of `σ`. It counts the orbits when
there are finitely many and is zero when there are infinitely many. -/
def orbitCount (σ : Equiv.Perm X) : ℕ :=
  Nat.card (MulAction.orbitRel.Quotient (Subgroup.zpowers σ) X)

/-- **DEFINITION**. Every state lies in the orbit of every other state. This holds vacuously on
an empty state space. -/
def OneOrbit (σ : Equiv.Perm X) : Prop :=
  ∀ x y : X, y ∈ orbitOf σ x

/-- **THEOREM**. If every cycle of `σ` on a finite state space has length `n`, the state space
has size `orbitCount σ * n`. -/
theorem card_eq_orbitCount_mul_cycleLen (σ : Equiv.Perm X) (n : ℕ) (h : ∀ x, cycleLen σ x = n) :
    Nat.card X = orbitCount σ * n := by
  classical
  have : Fintype X := Fintype.ofFinite X
  calc
    Nat.card X = Nat.card (Σ _ω : MulAction.orbitRel.Quotient (Subgroup.zpowers σ) X,
        (MulAction.orbit (Subgroup.zpowers σ) (Quotient.out _ω) : Set X)) :=
      Nat.card_congr (MulAction.selfEquivSigmaOrbits (G := Subgroup.zpowers σ) (α := X))
    _ = ∑ ω : MulAction.orbitRel.Quotient (Subgroup.zpowers σ) X,
        Nat.card (MulAction.orbit (Subgroup.zpowers σ) (Quotient.out ω) : Set X) :=
      Nat.card_sigma
    _ = ∑ ω : MulAction.orbitRel.Quotient (Subgroup.zpowers σ) X,
        (MulAction.orbit (Subgroup.zpowers σ) (Quotient.out ω) : Set X).ncard :=
      Finset.sum_congr rfl fun ω _ => (ncard_eq_natCard _).symm
    _ = ∑ _ω : MulAction.orbitRel.Quotient (Subgroup.zpowers σ) X, n := by
      refine Finset.sum_congr rfl fun ω _ => ?_
      show (orbitOf σ (Quotient.out ω)).ncard = n
      rw [card_orbitOf, h (Quotient.out ω)]
    _ = orbitCount σ * n := by
      unfold orbitCount
      simp [Nat.card_eq_fintype_card, Finset.sum_const, Finset.card_univ]

omit [Finite X] in
/-- **THEOREM**. A nonempty type is one orbit exactly when the orbit count is `1`. -/
theorem oneOrbit_iff_orbitCount (σ : Equiv.Perm X) [Nonempty X] :
    OneOrbit σ ↔ orbitCount σ = 1 := by
  rw [OneOrbit, orbitCount]
  constructor
  · intro h
    have hsub : Subsingleton (MulAction.orbitRel.Quotient (Subgroup.zpowers σ) X) :=
      ⟨fun a b => Quotient.inductionOn₂ a b fun x y =>
        Quotient.eq.mpr (orbitRel_apply.mpr (h y x))⟩
    exact Nat.card_eq_one_iff_unique.mpr
      ⟨hsub, ⟨(⟦Classical.arbitrary X⟧ : MulAction.orbitRel.Quotient (Subgroup.zpowers σ) X)⟩⟩
  · intro h x y
    have hsub := (Nat.card_eq_one_iff_unique.mp h).1
    exact orbitRel_apply.mp (Quotient.eq.mp (hsub.elim ⟦y⟧ ⟦x⟧))

omit [Finite X] in
/-- **THEOREM**. One orbit is pretransitivity of the cyclic group generated by `σ`. -/
theorem oneOrbit_iff_isPretransitive (σ : Equiv.Perm X) :
    OneOrbit σ ↔ MulAction.IsPretransitive (Subgroup.zpowers σ) X := by
  constructor
  · intro h
    exact ⟨fun x y => mem_orbit_iff.mp (h x y)⟩
  · intro h x y
    exact mem_orbit_iff.mpr (h.exists_smul_eq x y)

/-! ### Prime-power clocks -/

/-- **DEFINITION**. For nonzero `n`, the multiset contains one entry `p ^ v_p(n)` for each
prime `p` dividing `n`. The multiset is empty for both `0` and `1`. -/
def primePowerMultiset (n : ℕ) : Multiset ℕ :=
  n.primeFactors.val.map fun p => p ^ n.factorization p

/-- **THEOREM**. The prime-power factors of a nonzero `n` multiply to `n`. -/
theorem primePowerMultiset_prod {n : ℕ} (hn : n ≠ 0) : (primePowerMultiset n).prod = n := by
  rw [primePowerMultiset]
  exact (Nat.prod_primeFactors_pow_factorization hn).symm

/-- **THEOREM**. The multiset of prime-power factors determines the nonzero number. -/
theorem primePowerMultiset_injective {m n : ℕ} (hm : m ≠ 0) (hn : n ≠ 0)
    (h : primePowerMultiset m = primePowerMultiset n) : m = n := by
  rw [← primePowerMultiset_prod hm, ← primePowerMultiset_prod hn, h]

/-- **THEOREM**. A clock of nonzero period is the product of the clocks indexed by its prime
divisors, stepped together. The multiset of their prime-power lengths determines the period. -/
theorem cycle_prime_roots (n : ℕ) (hn : n ≠ 0) :
    (∃ e : ZMod n ≃ ∀ p : n.primeFactors, ZMod ((p : ℕ) ^ n.factorization (p : ℕ)),
      ∀ x, e (x + 1) = fun p => e x p + 1) ∧
      (primePowerMultiset n).prod = n ∧
      ∀ {m : ℕ}, m ≠ 0 → primePowerMultiset m = primePowerMultiset n → m = n := by
  refine ⟨?_, primePowerMultiset_prod hn, fun hm h => primePowerMultiset_injective hm hn h⟩
  let eRing := ZMod.equivPi n hn
  refine ⟨eRing.toEquiv, fun x => ?_⟩
  have hadd : eRing (x + 1) = eRing x + 1 := by rw [map_add, map_one]
  ext p
  exact congrFun hadd p

/-! ### Two clocks, stepped together -/

/-- **DEFINITION**. The joint step of two clocks: both hands advance by one tick. -/
def pairStep (a b : ℕ) : Equiv.Perm (ZMod a × ZMod b) where
  toFun p := (p.1 + 1, p.2 + 1)
  invFun p := (p.1 - 1, p.2 - 1)
  left_inv p := by simp
  right_inv p := by simp

/-- **THEOREM**. After `k` joint steps both hands have advanced by `k`. -/
theorem pairStep_pow (a b k : ℕ) (p : ZMod a × ZMod b) :
    (pairStep a b ^ k) p = (p.1 + k, p.2 + k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', Equiv.Perm.mul_apply, ih]
    ext <;> simp [pairStep, Nat.cast_succ, add_assoc]

/-- **THEOREM**. A hand returns after `k` steps exactly when its modulus `a` divides `k`.
Here `addOrderOf (1 : ZMod a) = a`. At modulus zero, `addOrderOf` is zero for infinite
additive order, and only `k = 0` returns the hand to its starting point. -/
theorem zmod_add_self_iff (a k : ℕ) (x : ZMod a) : x + k = x ↔ a ∣ k := by
  rw [add_eq_left, ← Nat.smul_one_eq_cast, ← addOrderOf_dvd_iff_nsmul_eq_zero, ZMod.addOrderOf_one]

/-- **THEOREM**. The joint step returns to `(x, y)` exactly when both moduli divide the time. -/
theorem pairStep_pow_eq_self_iff (a b k : ℕ) (p : ZMod a × ZMod b) :
    (pairStep a b ^ k) p = p ↔ a ∣ k ∧ b ∣ k := by
  rw [pairStep_pow, Prod.ext_iff]
  constructor
  · intro ⟨h1, h2⟩
    exact ⟨(zmod_add_self_iff a k p.1).mp h1, (zmod_add_self_iff b k p.2).mp h2⟩
  · intro ⟨ha, hb⟩
    exact ⟨(zmod_add_self_iff a k p.1).mpr ha, (zmod_add_self_iff b k p.2).mpr hb⟩

/-- **THEOREM**. For positive `a` and `b`, the joint step on `ZMod a × ZMod b` has `gcd a b`
orbits. Each has size `lcm a b` and occupies a fraction `1 / gcd a b` of the product.
The joint step has one orbit exactly when `gcd a b = 1`. -/
theorem joint_orbit_card (a b : ℕ) (ha : 0 < a) (hb : 0 < b) :
    (∀ p : ZMod a × ZMod b, cycleLen (pairStep a b) p = Nat.lcm a b) ∧
      orbitCount (pairStep a b) = Nat.gcd a b ∧
      (∀ p : ZMod a × ZMod b, (orbitOf (pairStep a b) p).ncard * Nat.gcd a b = a * b) ∧
      (OneOrbit (pairStep a b) ↔ Nat.gcd a b = 1) := by
  have : NeZero a := ⟨ha.ne'⟩
  have : NeZero b := ⟨hb.ne'⟩
  have hlen : ∀ p, cycleLen (pairStep a b) p = Nat.lcm a b := by
    intro p
    apply cycleLen_eq_of_return_iff
    intro k
    rw [pairStep_pow_eq_self_iff, Nat.lcm_dvd_iff]
  have hgcd_lcm : Nat.gcd a b * Nat.lcm a b = a * b := Nat.gcd_mul_lcm a b
  have hlcm_pos : 0 < Nat.lcm a b := by
    have hmul : 0 < a * b := Nat.mul_pos ha hb
    refine Nat.pos_of_ne_zero ?_
    intro h
    have : a * b = 0 := by rw [← hgcd_lcm, h, mul_zero]
    exact hmul.ne' this
  have hcard : Nat.card (ZMod a × ZMod b) = orbitCount (pairStep a b) * Nat.lcm a b :=
    card_eq_orbitCount_mul_cycleLen (pairStep a b) (Nat.lcm a b) hlen
  have hprod : Nat.card (ZMod a × ZMod b) = a * b := by
    rw [Nat.card_eq_fintype_card, Fintype.card_prod, ZMod.card, ZMod.card]
  have hmul : orbitCount (pairStep a b) * Nat.lcm a b = Nat.gcd a b * Nat.lcm a b := by
    calc
      orbitCount (pairStep a b) * Nat.lcm a b = Nat.card (ZMod a × ZMod b) := hcard.symm
      _ = a * b := hprod
      _ = Nat.gcd a b * Nat.lcm a b := hgcd_lcm.symm
  have hcount : orbitCount (pairStep a b) = Nat.gcd a b :=
    Nat.eq_of_mul_eq_mul_right hlcm_pos hmul
  refine ⟨hlen, hcount, ?_, ?_⟩
  · intro p
    rw [card_orbitOf, hlen p, mul_comm, hgcd_lcm]
  · rw [oneOrbit_iff_orbitCount, hcount]

/-! ### A family of clocks -/

/-- **DEFINITION**. The joint step of a family of clocks: every hand advances by one tick. -/
def clockStep {ι : Type*} (n : ι → ℕ) : Equiv.Perm (∀ i, ZMod (n i)) where
  toFun x i := x i + 1
  invFun x i := x i - 1
  left_inv x := by funext i; simp
  right_inv x := by funext i; simp

/-- **THEOREM**. After `k` joint steps every hand has advanced by `k`. -/
theorem clockStep_pow {ι : Type*} (n : ι → ℕ) (k : ℕ) (x : ∀ i, ZMod (n i)) :
    (clockStep n ^ k) x = fun i => x i + k := by
  induction k with
  | zero =>
    ext i
    simp
  | succ k ih =>
    ext i
    rw [pow_succ', Equiv.Perm.mul_apply, ih]
    simp [clockStep, Nat.cast_succ, add_assoc]

/-- **THEOREM**. The joint step returns exactly when every modulus divides the time. -/
theorem clockStep_pow_eq_self_iff {ι : Type*} (n : ι → ℕ) (k : ℕ) (x : ∀ i, ZMod (n i)) :
    (clockStep n ^ k) x = x ↔ ∀ i, n i ∣ k := by
  rw [clockStep_pow, funext_iff]
  constructor
  · intro h i
    exact (zmod_add_self_iff (n i) k (x i)).mp (h i)
  · intro h i
    exact (zmod_add_self_iff (n i) k (x i)).mpr (h i)

/-- **THEOREM**. For a finite family of clocks, `cycleLen (clockStep n) x` is the lcm of the
moduli. If any modulus is zero, the lcm and `cycleLen` are zero because no positive step
returns the joint state to `x`. -/
theorem cycleLen_clockStep {ι : Type*} [Fintype ι] (n : ι → ℕ)
    (x : ∀ i, ZMod (n i)) : cycleLen (clockStep n) x = Finset.univ.lcm n := by
  apply cycleLen_eq_of_return_iff
  intro k
  rw [clockStep_pow_eq_self_iff, Finset.lcm_dvd_iff]
  simp [Finset.mem_univ]

/-- **THEOREM**. If one prime divides two periods, its exponent in the product is strictly larger
than its exponent in the least common multiple. -/
private theorem factorization_shared_prime_lt {ι : Type*} [Fintype ι] (n : ι → ℕ)
    (hn : ∀ i, 0 < n i) {i j : ι} (hij : i ≠ j) {p : ℕ} (hp : p.Prime) (hpi : p ∣ n i)
    (hpj : p ∣ n j) :
    (Finset.univ.lcm n).factorization p < (Finset.univ.prod n).factorization p := by
  have : DecidableEq ι := Classical.decEq ι
  let f : ι → ℕ := fun t => (n t).factorization p
  have hi : 0 < f i := Nat.Prime.factorization_pos_of_dvd hp (hn i).ne' hpi
  have hj : 0 < f j := Nat.Prime.factorization_pos_of_dvd hp (hn j).ne' hpj
  have hi_mem : i ∈ Finset.univ.erase j := Finset.mem_erase.mpr ⟨hij, Finset.mem_univ i⟩
  have hi_le : f i ≤ (Finset.univ.erase j).sum f :=
    Finset.single_le_sum (fun _ _ => Nat.zero_le _) hi_mem
  have hs_pos : 0 < (Finset.univ.erase j).sum f := lt_of_lt_of_le hi hi_le
  have hsup_le : Finset.univ.sup f ≤ f j ⊔ (Finset.univ.erase j).sum f := by
    refine Finset.sup_le fun t ht => ?_
    by_cases htj : t = j
    · subst htj
      exact le_sup_left
    · exact le_trans (Finset.single_le_sum (fun _ _ => Nat.zero_le _)
        (Finset.mem_erase.mpr ⟨htj, ht⟩)) le_sup_right
  have hmax : f j ⊔ (Finset.univ.erase j).sum f < f j + (Finset.univ.erase j).sum f := by
    rcases le_total (f j) ((Finset.univ.erase j).sum f) with hle | hle
    · rw [sup_eq_right.mpr hle]
      exact Nat.lt_add_of_pos_left hj
    · rw [sup_eq_left.mpr hle]
      exact Nat.lt_add_of_pos_right hs_pos
  have hsum : f j + (Finset.univ.erase j).sum f = Finset.univ.sum f := by
    rw [add_comm]
    exact Finset.sum_erase_add Finset.univ f (Finset.mem_univ j)
  have hlt : Finset.univ.sup f < Finset.univ.sum f :=
    lt_of_le_of_lt hsup_le (hmax.trans_eq hsum)
  rw [Finset.factorization_lcm (fun t _ => (hn t).ne') p,
    Nat.factorization_prod_apply (fun t _ => (hn t).ne')]
  exact hlt

/-- **THEOREM**. For a finite family of positive integers, the least common multiple equals
the product if and only if the integers are pairwise coprime. -/
theorem lcm_eq_prod_iff_pairwise {ι : Type*} [Fintype ι] (n : ι → ℕ) (hn : ∀ i, 0 < n i) :
    Finset.univ.lcm n = Finset.univ.prod n ↔
      Pairwise fun i j => Nat.Coprime (n i) (n j) := by
  constructor
  · intro heq i j hij
    by_contra hnc
    obtain ⟨p, hp, hpi, hpj⟩ := Nat.Prime.not_coprime_iff_dvd.mp hnc
    have hlt := factorization_shared_prime_lt n hn hij hp hpi hpj
    rw [heq] at hlt
    exact lt_irrefl _ hlt
  · intro hpw
    refine Finset.lcm_eq_prod ?_
    intro x _ y _ hxy
    exact hpw hxy

/-- **THEOREM**. For a finite family of clocks of positive lengths, the joint step has one
orbit exactly when the least common multiple of the lengths equals their product. -/
theorem oneOrbit_clockStep_iff_lcm_eq_prod {ι : Type*} [Fintype ι] (n : ι → ℕ)
    (hn : ∀ i, 0 < n i) :
    OneOrbit (clockStep n) ↔ Finset.univ.lcm n = Finset.univ.prod n := by
  have : DecidableEq ι := Classical.decEq ι
  have : ∀ i, NeZero (n i) := fun i => ⟨(hn i).ne'⟩
  have hlen : ∀ x, cycleLen (clockStep n) x = Finset.univ.lcm n :=
    cycleLen_clockStep n
  have hcard := card_eq_orbitCount_mul_cycleLen (clockStep n) (Finset.univ.lcm n) hlen
  have hpi : Nat.card (∀ i, ZMod (n i)) = Finset.univ.prod n := by
    rw [Nat.card_eq_fintype_card, Fintype.card_pi]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [ZMod.card]
  rw [hpi] at hcard
  have hprod_pos : 0 < Finset.univ.prod n :=
    Nat.pos_of_ne_zero (Finset.prod_ne_zero_iff.mpr fun i _ => (hn i).ne')
  have : Nonempty (∀ i, ZMod (n i)) := ⟨fun _ => 0⟩
  constructor
  · intro h
    rw [(oneOrbit_iff_orbitCount (clockStep n)).mp h, one_mul] at hcard
    exact hcard.symm
  · intro heq
    rw [heq] at hcard
    have hmul : orbitCount (clockStep n) * Finset.univ.prod n = 1 * Finset.univ.prod n := by
      rw [one_mul]
      exact hcard.symm
    exact (oneOrbit_iff_orbitCount (clockStep n)).mpr
      (Nat.eq_of_mul_eq_mul_right hprod_pos hmul)

/-- **THEOREM**. Pairwise coprime lengths are exactly the lengths that share no prime. -/
theorem pairwise_coprime_iff_no_shared_prime {ι : Type*} (n : ι → ℕ) :
    Pairwise (fun i j => Nat.Coprime (n i) (n j)) ↔
      ∀ p, p.Prime → ∀ i j, i ≠ j → ¬ (p ∣ n i ∧ p ∣ n j) := by
  constructor
  · intro h p hp i j hij hpij
    have hdvd : p ∣ Nat.gcd (n i) (n j) := Nat.dvd_gcd hpij.1 hpij.2
    rw [(h hij).gcd_eq_one] at hdvd
    exact hp.not_dvd_one hdvd
  · intro h i j hij
    by_contra hnc
    obtain ⟨p, hp, hpi, hpj⟩ := Nat.Prime.not_coprime_iff_dvd.mp hnc
    exact h p hp i j hij ⟨hpi, hpj⟩

/-- **THEOREM**. A finite family of positive-length clocks has one joint orbit exactly when
its lengths are pairwise coprime. -/
theorem oneOrbit_clockStep_iff_pairwise_coprime {ι : Type*} [Fintype ι] (n : ι → ℕ)
    (hn : ∀ i, 0 < n i) :
    OneOrbit (clockStep n) ↔ Pairwise fun i j => Nat.Coprime (n i) (n j) :=
  (oneOrbit_clockStep_iff_lcm_eq_prod n hn).trans (lcm_eq_prod_iff_pairwise n hn)

/-- **THEOREM**. Two clocks of positive lengths have as many joint orbits as their gcd,
including when both lengths are equal. -/
theorem orbitCount_pairStep (a b : ℕ) (ha : 0 < a) (hb : 0 < b) :
    orbitCount (pairStep a b) = Nat.gcd a b :=
  (joint_orbit_card a b ha hb).2.1

private theorem clockStep_legacy_bundle {ι : Type*} [Fintype ι] (n : ι → ℕ)
    (hn : ∀ i, 0 < n i) :
    (OneOrbit (clockStep n) ↔ Pairwise fun i j => Nat.Coprime (n i) (n j)) ∧
      (Pairwise (fun i j => Nat.Coprime (n i) (n j)) ↔
        ∀ p, p.Prime → ∀ i j, i ≠ j → ¬ (p ∣ n i ∧ p ∣ n j)) ∧
      ∀ i j, orbitCount (pairStep (n i) (n j)) = Nat.gcd (n i) (n j) :=
  ⟨oneOrbit_clockStep_iff_pairwise_coprime n hn, pairwise_coprime_iff_no_shared_prime n,
    fun i j => orbitCount_pairStep (n i) (n j) (hn i) (hn j)⟩

@[deprecated oneOrbit_clockStep_iff_pairwise_coprime +typeChanged (since := "2026-12-11")]
alias noncolliding_iff_disjoint_prime_roots := clockStep_legacy_bundle

#print axioms reversible_orbits_are_cycles
#print axioms eq_iUnion_orbitOf_of_mapsTo
#print axioms exists_pos_inverse_pow
#print axioms cycle_prime_roots
#print axioms joint_orbit_card
#print axioms cycleLen_clockStep
#print axioms oneOrbit_clockStep_iff_pairwise_coprime
#print axioms orbitCount_pairStep

end

end Unification.ReversibleRoots
