import Mathlib.Tactic
import Mathlib.Data.ZMod.QuotientRing
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.GroupTheory.Perm.Cycle.Type
import Mathlib.GroupTheory.GroupAction.Quotient
import Mathlib.Dynamics.PeriodicPts.Lemmas

namespace Unification.ReversibleRoots

open Function MulAction

noncomputable section

variable {X : Type*} [Finite X]

/-! ### Orbits of a reversible step -/

/-- **DEFINITION**. The orbit of `x` under the reversible step `σ`. -/
def orbitOf (σ : Equiv.Perm X) (x : X) : Set X :=
  MulAction.orbit (Subgroup.zpowers σ) x

theorem mem_orbitOf_iff (σ : Equiv.Perm X) (x y : X) :
    y ∈ orbitOf σ x ↔ ∃ k : ℕ, (σ ^ k) x = y := by
  constructor
  · intro hy
    obtain ⟨g, hg⟩ := mem_orbit_iff.mp hy
    have hgz := g.2
    rw [← mem_powers_iff_mem_zpowers (x := σ), Submonoid.mem_powers_iff (↑g) σ] at hgz
    obtain ⟨k, hk⟩ := hgz
    rw [hk] at hg
    exact ⟨k, hg⟩
  · rintro ⟨k, hk⟩
    have hmem : (σ ^ k : Equiv.Perm X) ∈ Subgroup.zpowers σ :=
      (mem_powers_iff_mem_zpowers (x := σ) (y := σ ^ k)).mpr
        ((Submonoid.mem_powers_iff (σ ^ k) σ).mpr ⟨k, rfl⟩)
    exact mem_orbit_iff.mpr ⟨⟨σ ^ k, hmem⟩, hk⟩

theorem orbitOf_trans (σ : Equiv.Perm X) {x y z : X} (hy : y ∈ orbitOf σ x)
    (hz : z ∈ orbitOf σ y) : z ∈ orbitOf σ x := by
  obtain ⟨a, ha⟩ := (mem_orbitOf_iff σ x y).mp hy
  obtain ⟨b, hb⟩ := (mem_orbitOf_iff σ y z).mp hz
  refine (mem_orbitOf_iff σ x z).mpr ⟨a + b, ?_⟩
  rw [Nat.add_comm, pow_add, Equiv.Perm.mul_apply, ha, hb]

theorem perm_inverse_pow (σ : Equiv.Perm X) (a : ℕ) : ∃ b : ℕ, (σ ^ b) * (σ ^ a) = 1 := by
  have hN : 1 ≤ orderOf σ := orderOf_pos σ
  refine ⟨a * (orderOf σ - 1), ?_⟩
  calc
    (σ ^ (a * (orderOf σ - 1))) * (σ ^ a) = σ ^ (a * (orderOf σ - 1) + a) := (pow_add _ _ _).symm
    _ = σ ^ (a * orderOf σ) := by
      congr 1
      rw [Nat.mul_sub, mul_one]
      exact Nat.sub_add_cancel (Nat.mul_le_mul_left a hN)
    _ = 1 := by rw [Nat.mul_comm, pow_mul, pow_orderOf_eq_one, one_pow]

theorem orbitOf_symm (σ : Equiv.Perm X) {x y : X} (hy : y ∈ orbitOf σ x) : x ∈ orbitOf σ y := by
  obtain ⟨a, rfl⟩ := (mem_orbitOf_iff σ x y).mp hy
  obtain ⟨b, hb⟩ := perm_inverse_pow σ a
  refine (mem_orbitOf_iff σ _ x).mpr ⟨b, ?_⟩
  rw [← Equiv.Perm.mul_apply, hb, Equiv.Perm.one_apply]

theorem orbitOf_eq_of_mem (σ : Equiv.Perm X) {x y : X} (hy : y ∈ orbitOf σ x) :
    orbitOf σ y = orbitOf σ x :=
  Set.eq_of_subset_of_subset
    (fun _ hz => orbitOf_trans σ hy hz)
    (fun _ hz => orbitOf_trans σ (orbitOf_symm σ hy) hz)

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

/-- **THEOREM**. Nothing is lost and nothing settles: every state lies in an orbit, and two orbits
are the same orbit or disjoint. -/
theorem orbits_partition (σ : Equiv.Perm X) :
    (⋃ x : X, orbitOf σ x) = Set.univ ∧
      ∀ x y : X, orbitOf σ x = orbitOf σ y ∨ Disjoint (orbitOf σ x) (orbitOf σ y) := by
  refine ⟨Set.eq_univ_of_univ_subset ?_, orbitOf_eq_or_disjoint σ⟩
  intro x _
  exact Set.mem_iUnion.mpr ⟨x, mem_orbit_self x⟩

/-! ### Every orbit is a clock -/

/-- **THEOREM**. Poincaré recurrence: every state returns under a reversible step. -/
theorem reversible_return (σ : Equiv.Perm X) (x : X) : ∃ n, 0 < n ∧ (σ ^ n) x = x :=
  ⟨orderOf σ, orderOf_pos σ, by rw [pow_orderOf_eq_one, Equiv.Perm.one_apply]⟩

/-- **DEFINITION**. The length of the cycle through `x`: its least positive return time. -/
def cycleLen (σ : Equiv.Perm X) (x : X) : ℕ :=
  minimalPeriod σ x

theorem isPeriodicPt_iff (σ : Equiv.Perm X) (x : X) (k : ℕ) :
    Function.IsPeriodicPt σ k x ↔ (σ ^ k) x = x := by
  simp only [Function.IsPeriodicPt, Function.IsFixedPt]
  rw [Equiv.Perm.coe_pow]

theorem cycleLen_pos (σ : Equiv.Perm X) (x : X) : 0 < cycleLen σ x :=
  minimalPeriod_pos_iff_mem_periodicPts.mpr
    (mem_periodicPts.mpr ⟨orderOf σ, orderOf_pos σ, (isPeriodicPt_iff σ x _).mpr
      (by rw [pow_orderOf_eq_one, Equiv.Perm.one_apply])⟩)

theorem pow_apply_iterate_eq_self_iff (σ : Equiv.Perm X) (x : X) (m k : ℕ) :
    (σ ^ k) ((σ ^ m) x) = (σ ^ m) x ↔ (σ ^ k) x = x := by
  rw [← Equiv.Perm.mul_apply, pow_mul_comm, Equiv.Perm.mul_apply]
  exact EquivLike.apply_eq_iff_eq (f := (σ ^ m)) (x := (σ ^ k) x) (y := x)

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

theorem clockMap_natCast (σ : Equiv.Perm X) (x : X) (m : ℕ) :
    clockMap σ x (m : ZMod (cycleLen σ x)) = (σ ^ m) x := by
  have hval : ((m : ZMod (cycleLen σ x)).val) = m % cycleLen σ x := ZMod.val_natCast _ _
  have hsplit : (σ ^ m) x = (σ ^ (cycleLen σ x * (m / cycleLen σ x) + m % cycleLen σ x)) x := by
    congr 2
    exact (Nat.div_add_mod m (cycleLen σ x)).symm
  rw [clockMap, hval, hsplit, pow_add, Equiv.Perm.mul_apply]
  exact ((pow_apply_iterate_eq_self_iff σ x (m % cycleLen σ x) _).mp
    ((pow_eq_self_iff σ x _).mpr (dvd_mul_right _ _))).symm

theorem clockMap_mem_orbitOf (σ : Equiv.Perm X) (x : X) (k : ZMod (cycleLen σ x)) :
    clockMap σ x k ∈ orbitOf σ x :=
  (mem_orbitOf_iff σ x _).mpr ⟨k.val, rfl⟩

theorem clockMap_succ (σ : Equiv.Perm X) (x : X) (k : ZMod (cycleLen σ x)) :
    clockMap σ x (k + 1) = σ (clockMap σ x k) := by
  have hN : NeZero (cycleLen σ x) := ⟨(cycleLen_pos σ x).ne'⟩
  have h : (((k.val + 1 : ℕ) : ZMod (cycleLen σ x))) = k + 1 := by
    exact_mod_cast rfl
  rw [← h, clockMap_natCast, clockMap, pow_succ', Equiv.Perm.mul_apply]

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
    rw [← pow_apply_iterate_eq_self_iff (σ := σ) (m := a.val) (k := d), ← Equiv.Perm.mul_apply,
      ← pow_add, Nat.add_comm, hd]
    exact hab
  have hdvd := (pow_eq_self_iff σ x d).mp hret
  have hd0 : d = 0 := Nat.eq_zero_of_dvd_of_lt hdlt hdvd
  apply ZMod.val_injective
  rw [hd, hd0, add_zero]

theorem clockMap_injective (σ : Equiv.Perm X) (x : X) : Function.Injective (clockMap σ x) := by
  intro a b hab
  rcases le_total a.val b.val with h | h
  · exact clockMap_eq_of_val_le σ x a b hab h
  · exact (clockMap_eq_of_val_le σ x b a hab.symm h).symm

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

theorem orbitClock_apply (σ : Equiv.Perm X) (x : X) (k : ZMod (cycleLen σ x)) :
    (orbitClock σ x k : X) = (σ ^ k.val) x :=
  rfl

theorem orbitClock_zero (σ : Equiv.Perm X) (x : X) : (orbitClock σ x 0 : X) = x := by
  rw [orbitClock_apply]
  have : (0 : ZMod (cycleLen σ x)).val = 0 := ZMod.val_zero
  rw [this, pow_zero, Equiv.Perm.one_apply]

theorem orbitClock_succ (σ : Equiv.Perm X) (x : X) (k : ZMod (cycleLen σ x)) :
    (orbitClock σ x (k + 1) : X) = σ (orbitClock σ x k) :=
  clockMap_succ σ x k

theorem ncard_eq_natCard {α : Type*} [Finite α] (s : Set α) : s.ncard = Nat.card s := by
  haveI : Fintype s := Fintype.ofFinite _
  rw [Set.ncard_eq_toFinset_card', Set.toFinset_card, Nat.card_eq_fintype_card]

theorem natCard_ZMod (n : ℕ) [NeZero n] : Nat.card (ZMod n) = n := by
  exact Nat.card_eq_fintype_card.trans (ZMod.card n)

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

theorem cycleLen_eq_of_return_iff (σ : Equiv.Perm X) (x : X) (n : ℕ)
    (h : ∀ k : ℕ, (σ ^ k) x = x ↔ n ∣ k) : cycleLen σ x = n :=
  Nat.dvd_antisymm ((pow_eq_self_iff σ x n).mp ((h n).mpr (dvd_refl n)))
    (by rw [← h (cycleLen σ x)]; exact (pow_eq_self_iff σ x _).mpr (dvd_refl _))

/-! ### Counting orbits -/

/-- **DEFINITION**. The number of orbits of a reversible step. -/
def orbitCount (σ : Equiv.Perm X) : ℕ :=
  Nat.card (MulAction.orbitRel.Quotient (Subgroup.zpowers σ) X)

/-- **DEFINITION**. One orbit: the step carries every state to every other. -/
def OneOrbit (σ : Equiv.Perm X) : Prop :=
  ∀ x y : X, y ∈ orbitOf σ x

theorem card_eq_orbitCount_mul_cycleLen (σ : Equiv.Perm X) (n : ℕ) (h : ∀ x, cycleLen σ x = n) :
    Nat.card X = orbitCount σ * n := by
  classical
  haveI : Fintype X := Fintype.ofFinite X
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
      rw [Nat.card_eq_fintype_card, Finset.sum_const, nsmul_eq_mul, Finset.card_univ]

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
    exact orbitRel_apply.mp (Quotient.eq.mp (hsub.all _ _))

theorem oneOrbit_iff_isPretransitive (σ : Equiv.Perm X) :
    OneOrbit σ ↔ MulAction.IsPretransitive (Subgroup.zpowers σ) X := by
  show (∀ x y : X, y ∈ MulAction.orbit (Subgroup.zpowers σ) x) ↔ _
  exact (isPretransitive_iff _ _).trans fun x y => mem_orbit_iff

end
