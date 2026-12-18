import Unification.EmergentNavierStokes
import Unification.Metatime

/-!
# The registration core: time as a count of registrations, one clock per system

This module states once the objects that the programme's time modules share
(`docs/ONTOLOGY.md`, `docs/REGISTRATION_CORE.md`).

**Model.** A history is parametrised by a preordered set `P`. The parameter is a label and
carries no physical meaning: every definition here is unchanged by a monotone surjective change
of parameter (`unending_reparam_iff`, `ends_reparam_iff`, `Shares.reparam`). A `TickCount` is the
cumulative number of registrations made along the history by one registering system. Its time
is that count.

Every registering system has its own count, so there are as many clocks as systems. Two of them *share a clock* when each count advances at a rate bounded
above and below by the other's (`SharedClock`). A count is *unending* when it exceeds every
number and *ends* when it is bounded.

**What is proved.**
* `ends_of_budget`: a count whose every tick is paid at a fixed price from a nonnegative budget
  ends.
* `sharedClock_equivalence`: sharing a clock is an equivalence relation; each class is one
  time.
* `no_shared_clock`: an unending count and an ending count share no clock.
* `no_global_clock`: in any family containing an unending count and an ending count, no clock
  is shared by all.
* `dilation_unbounded`: between a fixed moment and later ones, the unending count advances by
  any amount while the ending count advances by at most a fixed amount.
* `two_clocks`: the three statements together, for an inside count that is unending and an
  outside count paid from a budget.
* Instances: the registered time of a clocked flow (`fluidCount`, from `EmergentNavierStokes`),
  the work and own time of a `Metatime.RegisteredClock`, and thermal ticks of length `τ`
  (`thermalCount`); two thermal counts share a clock at ratio `τ₁ / τ₂` (`thermal_shares`).
* `fluid_two_clocks`: a flow whose registered time diverges has an unending inside count, and
  no count paid at a fixed price from a nonnegative budget shares a clock with it.

**What is not shown.** That a particular physical system has an unending inside count or a
budgeted outside count is the content of the instance modules, not of this one. The discrete
cut time of `TimeFromReversibleWhole` is not yet an instance.
-/

namespace Unification.RegistrationCore

open Set Filter
open scoped Topology

/-- The cumulative count of registrations made by one system along a history parametrised by
`P`. The system's time is this count. -/
structure TickCount (P : Type*) [Preorder P] where
  /-- Registrations made up to the moment `p`. -/
  count : P → ℝ
  /-- A registration is never undone. -/
  mono : Monotone count

namespace TickCount

variable {P Q : Type*} [Preorder P] [Preorder Q]

/-- Ticks made between two moments. -/
def elapsed (A : TickCount P) (p q : P) : ℝ := A.count q - A.count p

theorem elapsed_nonneg (A : TickCount P) {p q : P} (h : p ≤ q) : 0 ≤ A.elapsed p q :=
  sub_nonneg.2 (A.mono h)

theorem elapsed_add (A : TickCount P) (p q r : P) :
    A.elapsed p q + A.elapsed q r = A.elapsed p r := by
  simp only [elapsed]; ring

/-- The same count along a relabelled history. -/
def reparam (A : TickCount P) (φ : Q → P) (hφ : Monotone φ) : TickCount Q :=
  ⟨A.count ∘ φ, A.mono.comp hφ⟩

@[simp] theorem reparam_elapsed (A : TickCount P) (φ : Q → P) (hφ : Monotone φ) (a b : Q) :
    (A.reparam φ hφ).elapsed a b = A.elapsed (φ a) (φ b) := rfl

/-- The count exceeds every number: the system's time has no last moment. -/
def Unending (A : TickCount P) : Prop := ∀ K : ℝ, ∃ p, K < A.count p

/-- The count is bounded: the system registers only finitely much of the history. -/
def Ends (A : TickCount P) : Prop := BddAbove (range A.count)

theorem not_unending_iff_ends (A : TickCount P) : ¬ A.Unending ↔ A.Ends := by
  constructor
  · intro h
    unfold Unending at h
    push Not at h
    obtain ⟨K, hK⟩ := h
    exact ⟨K, by rintro _ ⟨p, rfl⟩; exact hK p⟩
  · rintro ⟨K, hK⟩ h
    obtain ⟨p, hp⟩ := h K
    exact absurd (hK ⟨p, rfl⟩) (not_le.2 hp)

/-- **THEOREM**. Being unending does not depend on the parametrisation. -/
theorem unending_reparam_iff (A : TickCount P) {φ : Q → P} (hφ : Monotone φ)
    (hs : Function.Surjective φ) : (A.reparam φ hφ).Unending ↔ A.Unending := by
  constructor
  · intro h K
    obtain ⟨q, hq⟩ := h K
    exact ⟨φ q, hq⟩
  · intro h K
    obtain ⟨p, hp⟩ := h K
    obtain ⟨q, rfl⟩ := hs p
    exact ⟨q, hp⟩

/-- **THEOREM**. Ending does not depend on the parametrisation. -/
theorem ends_reparam_iff (A : TickCount P) {φ : Q → P} (hφ : Monotone φ)
    (hs : Function.Surjective φ) : (A.reparam φ hφ).Ends ↔ A.Ends := by
  rw [← not_unending_iff_ends, ← not_unending_iff_ends, unending_reparam_iff A hφ hs]

/-- `B` advances at between `c` and `C` times the rate of `A`, over every stretch of the
history. -/
def Shares (A B : TickCount P) (c C : ℝ) : Prop :=
  0 < c ∧ 0 < C ∧
    ∀ p q, p ≤ q → c * A.elapsed p q ≤ B.elapsed p q ∧ B.elapsed p q ≤ C * A.elapsed p q

/-- The two systems share a clock: their counts advance at mutually bounded rates. -/
def SharedClock (A B : TickCount P) : Prop := ∃ c C, A.Shares B c C

theorem Shares.symm {A B : TickCount P} {c C : ℝ} (h : A.Shares B c C) :
    B.Shares A (1 / C) (1 / c) := by
  obtain ⟨hc, hC, h⟩ := h
  refine ⟨by positivity, by positivity, fun p q hpq => ?_⟩
  obtain ⟨h1, h2⟩ := h p q hpq
  constructor
  · calc 1 / C * B.elapsed p q ≤ 1 / C * (C * A.elapsed p q) :=
          mul_le_mul_of_nonneg_left h2 (by positivity)
      _ = A.elapsed p q := by field_simp
  · calc A.elapsed p q = 1 / c * (c * A.elapsed p q) := by field_simp
      _ ≤ 1 / c * B.elapsed p q := mul_le_mul_of_nonneg_left h1 (by positivity)

theorem SharedClock.symm {A B : TickCount P} (h : A.SharedClock B) : B.SharedClock A := by
  obtain ⟨c, C, h⟩ := h
  exact ⟨_, _, h.symm⟩

theorem Shares.refl (A : TickCount P) : A.Shares A 1 1 :=
  ⟨one_pos, one_pos, fun p q _ => by simp⟩

theorem Shares.trans {A B D : TickCount P} {c C c' C' : ℝ} (h : A.Shares B c C)
    (h' : B.Shares D c' C') : A.Shares D (c' * c) (C' * C) := by
  obtain ⟨hc, hC, h⟩ := h
  obtain ⟨hc', hC', h'⟩ := h'
  refine ⟨mul_pos hc' hc, mul_pos hC' hC, fun p q hpq => ?_⟩
  obtain ⟨h1, h2⟩ := h p q hpq
  obtain ⟨h3, h4⟩ := h' p q hpq
  constructor
  · calc c' * c * A.elapsed p q = c' * (c * A.elapsed p q) := by ring
      _ ≤ c' * B.elapsed p q := mul_le_mul_of_nonneg_left h1 hc'.le
      _ ≤ D.elapsed p q := h3
  · calc D.elapsed p q ≤ C' * B.elapsed p q := h4
      _ ≤ C' * (C * A.elapsed p q) := mul_le_mul_of_nonneg_left h2 hC'.le
      _ = C' * C * A.elapsed p q := by ring

theorem SharedClock.refl (A : TickCount P) : A.SharedClock A := ⟨1, 1, Shares.refl A⟩

theorem SharedClock.trans {A B D : TickCount P} (h : A.SharedClock B) (h' : B.SharedClock D) :
    A.SharedClock D := by
  obtain ⟨c, C, h⟩ := h
  obtain ⟨c', C', h'⟩ := h'
  exact ⟨_, _, h.trans h'⟩

/-- **THEOREM** (many clocks). Sharing a clock is an equivalence relation on the counts along a
history. Each class is one time, kept by the systems in it; there are as many times as
classes. -/
theorem sharedClock_equivalence : Equivalence (SharedClock (P := P)) :=
  ⟨SharedClock.refl, SharedClock.symm, SharedClock.trans⟩

/-- **THEOREM**. Sharing a clock does not depend on the parametrisation. -/
theorem Shares.reparam {A B : TickCount P} {c C : ℝ} (h : A.Shares B c C) (φ : Q → P)
    (hφ : Monotone φ) : (A.reparam φ hφ).Shares (B.reparam φ hφ) c C :=
  ⟨h.1, h.2.1, fun a b hab => h.2.2 (φ a) (φ b) (hφ hab)⟩

/-- **THEOREM**. A count whose ticks are each paid at the fixed price `ε` from a nonnegative
budget `E` ends. -/
theorem ends_of_budget {A : TickCount P} {E : P → ℝ} {ε : ℝ} (hε : 0 < ε)
    (hE : ∀ p, 0 ≤ E p) (p₀ : P)
    (hpay : ∀ p, ε * (A.count p - A.count p₀) ≤ E p₀ - E p) : A.Ends := by
  refine ⟨A.count p₀ + E p₀ / ε, ?_⟩
  rintro _ ⟨p, rfl⟩
  have h : A.count p - A.count p₀ ≤ E p₀ / ε := by
    rw [le_div_iff₀ hε]
    have h1 := hpay p
    have h2 := hE p
    rw [mul_comm] at h1
    linarith
  linarith

end TickCount

open TickCount

section Linear

variable {P : Type*} [LinearOrder P] {A B : TickCount P}

/-- **THEOREM** (the clocks decorrelate). A system whose count is unending and a system whose
count ends share no clock. -/
theorem no_shared_clock (hA : A.Unending) (hB : B.Ends) : ¬ A.SharedClock B := by
  rintro ⟨c, C, hc, -, h⟩
  obtain ⟨M, hM⟩ := hB
  obtain ⟨p₀, -⟩ := hA 0
  obtain ⟨p, hp⟩ := hA (A.count p₀ + (M - B.count p₀) / c)
  have h2 : 0 ≤ (M - B.count p₀) / c := div_nonneg (sub_nonneg.2 (hM ⟨p₀, rfl⟩)) hc.le
  have hle : p₀ ≤ p := by
    by_contra hn
    have h1 := A.mono (not_le.1 hn).le
    linarith
  have h3 := (h p₀ p hle).1
  have h4 : B.count p ≤ M := hM ⟨p, rfl⟩
  have h5 : (M - B.count p₀) / c < A.count p - A.count p₀ := by linarith
  have h6 : M - B.count p₀ < (A.count p - A.count p₀) * c := (div_lt_iff₀ hc).1 h5
  simp only [elapsed] at h3
  linarith

/-- **THEOREM** (no global clock). Take any family of systems along one history. If one system's
count is unending and another's ends, no clock is shared by all of them: there is no count `G`
with which every system shares a clock. -/
theorem no_global_clock {ι : Type*} (A : ι → TickCount P) {i j : ι} (hi : (A i).Unending)
    (hj : (A j).Ends) : ¬ ∃ G : TickCount P, ∀ k, G.SharedClock (A k) := by
  rintro ⟨G, hG⟩
  exact no_shared_clock hi hj ((hG i).symm.trans (hG j))

/-- **THEOREM** (dilation). From any moment `p₀` on, the unending count advances by any amount
`K` while the ending count advances by at most a fixed `M`: ticks of `A` per tick of `B` are
unbounded. -/
theorem dilation_unbounded (hA : A.Unending) (hB : B.Ends) (p₀ : P) :
    ∃ M : ℝ, ∀ K : ℝ, ∃ p, p₀ ≤ p ∧ K ≤ A.elapsed p₀ p ∧ B.elapsed p₀ p ≤ M := by
  obtain ⟨M, hM⟩ := hB
  refine ⟨M - B.count p₀, fun K => ?_⟩
  obtain ⟨p, hp⟩ := hA (A.count p₀ + max K 0)
  have hmax := le_max_right K 0
  have hle : p₀ ≤ p := by
    by_contra hn
    have h1 := A.mono (not_le.1 hn).le
    linarith
  refine ⟨p, hle, ?_, ?_⟩
  · simp only [elapsed]
    linarith [le_max_left K 0]
  · simp only [elapsed]
    linarith [hM ⟨p, rfl⟩]

/-- **THEOREM** (a pair of clocks). The pairwise case of the many-clock picture. Let the inside count `A` be unending and let every tick of the
outside count `B` be paid at a fixed price from a nonnegative budget. Then `B` ends, the two
share no clock, and `A` advances without bound per bounded advance of `B`. -/
theorem two_clocks (hA : A.Unending) {E : P → ℝ} {ε : ℝ} (hε : 0 < ε) (hE : ∀ p, 0 ≤ E p)
    (p₀ : P) (hpay : ∀ p, ε * (B.count p - B.count p₀) ≤ E p₀ - E p) :
    B.Ends ∧ ¬ A.SharedClock B ∧
      ∃ M : ℝ, ∀ K : ℝ, ∃ p, p₀ ≤ p ∧ K ≤ A.elapsed p₀ p ∧ B.elapsed p₀ p ≤ M :=
  have hB := ends_of_budget hε hE p₀ hpay
  ⟨hB, no_shared_clock hA hB, dilation_unbounded hA hB p₀⟩

end Linear

/-! ### Instances -/

section Thermal

/-- Ticks of fixed length `τ` in a parameter `t`: the count of a thermal clock of thermal time
`τ = ħβ`. -/
noncomputable def thermalCount (τ : ℝ) (hτ : 0 < τ) : TickCount ℝ :=
  ⟨fun t => t / τ, fun _ _ h => div_le_div_of_nonneg_right h hτ.le⟩

/-- **THEOREM**. Two thermal clocks share a clock, at rate ratio `τ₁ / τ₂`. -/
theorem thermal_shares {τ₁ τ₂ : ℝ} (h₁ : 0 < τ₁) (h₂ : 0 < τ₂) :
    (thermalCount τ₁ h₁).Shares (thermalCount τ₂ h₂) (τ₁ / τ₂) (τ₁ / τ₂) := by
  refine ⟨div_pos h₁ h₂, div_pos h₁ h₂, fun p q _ => ?_⟩
  have h : τ₁ / τ₂ * (thermalCount τ₁ h₁).elapsed p q = (thermalCount τ₂ h₂).elapsed p q := by
    simp only [elapsed, thermalCount]
    field_simp
  exact ⟨h.le, h.ge⟩

end Thermal

section Metatime

open Unification.Metatime

/-- The record work of a registered clock, as a count. -/
def workCount (C : RegisteredClock) : TickCount ℝ := ⟨C.work, C.work_mono⟩

/-- The own time of a registered clock, as a count. -/
def ownTimeCount (C : RegisteredClock) : TickCount ℝ := ⟨C.ownTime, C.time_mono⟩

/-- **THEOREM**. A registered clock's records advance at most at its channel rate per unit of
its own time. -/
theorem work_le_rate_ownTime (C : RegisteredClock) {s t : ℝ} (hst : s ≤ t) :
    (workCount C).elapsed s t ≤ C.channel.rate * (ownTimeCount C).elapsed s t :=
  C.rate_bound s t hst

end Metatime

section Fluid

open Unification.EmergentNavierStokes

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {F : E → E}

/-- The registered time of a clocked flow, as the flow's inside count on `[0, T★)`. -/
noncomputable def fluidCount (S : ClockedSolution F) (c : Clock E) : TickCount (Ico (0 : ℝ) S.T) :=
  ⟨fun t => regTime S c t, fun a b hab => (regTime_strictMonoOn S c).monotoneOn a.2 b.2 hab⟩

/-- **THEOREM**. If registered time diverges at `T★`, the flow's inside count is unending. -/
theorem fluidCount_unending {S : ClockedSolution F} {c : Clock E}
    (hdiv : Tendsto (regTime S c) (𝓝[<] S.T) atTop) : (fluidCount S c).Unending := by
  intro K
  have h0 : 0 ≤ max K 0 + 1 := by have := le_max_right K 0; linarith
  obtain ⟨t, ht, hteq⟩ := regTime_surj hdiv h0
  refine ⟨⟨t, ht⟩, ?_⟩
  show K < regTime S c t
  rw [hteq]
  linarith [le_max_left K 0]

/-- **THEOREM** (two clocks of a blowup). Let a clocked flow have divergent registered time, and
let `B` be any count along it whose ticks are each paid at a fixed price `ε` from a nonnegative
budget `e`. Then the flow's inside count is unending, `B` ends, the two share no clock, and from
any moment the inside count advances without bound while `B` advances by at most a fixed
amount. -/
theorem fluid_two_clocks {S : ClockedSolution F} {c : Clock E}
    (hdiv : Tendsto (regTime S c) (𝓝[<] S.T) atTop) {B : TickCount (Ico (0 : ℝ) S.T)}
    {e : Ico (0 : ℝ) S.T → ℝ} {ε : ℝ} (hε : 0 < ε) (he : ∀ p, 0 ≤ e p)
    (p₀ : Ico (0 : ℝ) S.T) (hpay : ∀ p, ε * (B.count p - B.count p₀) ≤ e p₀ - e p) :
    (fluidCount S c).Unending ∧ B.Ends ∧ ¬ (fluidCount S c).SharedClock B ∧
      ∃ M : ℝ, ∀ K : ℝ, ∃ p, p₀ ≤ p ∧ K ≤ (fluidCount S c).elapsed p₀ p ∧ B.elapsed p₀ p ≤ M :=
  have hA := fluidCount_unending hdiv
  ⟨hA, two_clocks hA hε he p₀ hpay⟩

end Fluid

#print axioms TickCount.unending_reparam_iff
#print axioms TickCount.ends_of_budget
#print axioms TickCount.sharedClock_equivalence
#print axioms no_shared_clock
#print axioms no_global_clock
#print axioms dilation_unbounded
#print axioms two_clocks
#print axioms thermal_shares
#print axioms fluid_two_clocks

end Unification.RegistrationCore
