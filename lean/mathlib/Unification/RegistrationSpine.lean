import Unification.RegistrationSpine.ReadableSharp
import Unification.RegistrationSpine.ReadableClock
import Unification.RegistrationSpine.ThermalProduct
import Unification.RegistrationSpine.ShearTests
import Unification.RegistrationSpine.ThermalWork
import Unification.RegistrationSpine.ProbeFamily
import Unification.RegistrationSpine.BranchFreedom
import Unification.RegistrationSpine.Relay
import Unification.Hinge
import Unification.TimeFromReversibleWhole
import Unification.RegistrationSpine.Infall
import Unification.RegistrationSpine.PrimeTime
import Unification.RegistrationSpine.TimingEcho
import Unification.RegistrationSpine.Profiles

/-!
# Registration spine: relations, finite memory, record width and profile clocks

This is the single entry point. Relations alone require no clock. The finite cut
below introduces a step, the K41 comparison requires a separately queryable
record, and the final test identifies oscillator motion with similarity time.
RecordCone and Composition treat additive comparison readouts before HorizonTests
identifies their outputs with local frame labels under explicit geometric hypotheses.
LoopBounds rules out uniform nonzero real readings on compact phase spaces.
SmallSignal and FiniteProbe recover a local interval from reversible controls
at a fixed phase preparation. PhaseBalance characterizes path parity.
BranchFreedom shows this parity does not determine width. DetectorSelection
and ProbeCalibration derive a minimum of four real counters under a blindness
criterion. PredictiveWidth shows this remains necessary for one scalar.
ProbeFamily distinguishes a single record from a family of queries.
ThermalSelection compares repeat laws for confinement and phase response.
ThermalLink realizes the comparison and ThermalPeak treats finite resolution.
ShearRecall derives agreement from recovery of one scalar after
reversible relabelling. ShearTests supplies a failing oscillator.
ThermalShape proves independence of the confinement profile and
ThermalProduct identifies the extra composition rule for Gibbs weights.
ThermalWork separates an equilibrium free-energy difference from a reset.
CommonReceiver and AlignmentPotential derive an attractive phase
potential from the same comparison that captures collective energy.
PrimeCapture, PrimeEncounters and AlignmentCount distinguish recurrence
from the fraction of admissible signs. CommitInformation and CommitWork
separate reversible copying, recycled memory and an energy budget.
CaptureResolution bounds missed threshold crossings between samples.
PhaseMemory and PhaseBarrier exhibit two protected relative signs.
MemoryRoute and MemoryEncounter price switching with the bank attached.
MemorySelection, MemoryBoundary and MemoryThreshold identify the signal
strengths at which a driven minimum retains protection on disconnection.
MemoryValley and MemoryRelease construct the escape route to both wells.
CommitResolution connects the phase memory to PrimeBathArrow. Finite
energy tolerance yields two recurrent windows, an exponential density
bound, arbitrarily late gaps as the bank grows and reversal symmetry.
CommitHistory and CommitUpdate compare history overflow with overwrite
and parity on the prime-2 section of the two-mode detector.
HistoryGrowth and ReadableMemory force repeated mergers when the latest
sample remains decodable. ReadableClock supplies a quantitative rate
and the prime instance of the persistent-merger premise. ReadableSharp
attains the universal delay with a reversible single-marker source.
The registration results use Hinge directly. Unification imports both
this entry point and the separate emergent_spacetime capstone.
See docs/REGISTRATION_SPINE.md for the boundaries between these assumptions.
-/

namespace Unification.RegistrationSpine
open TimeFromReversibleWhole
open Real ClockSlice

section Memory
variable {G V : Type*} [AddCommGroup G]

/-- Only the first register changes. The second is a reference of unknown value. -/
def store (p : G × G) (o : G) : G × G := (p.1 + o, p.2)

/-- An exact decoder exists for unrestricted observations precisely when the
reference determines the initial writable offset on the allowed preparations. -/
theorem preparation (K : Set (G × G)) :
    (∀ p ∈ K, ∀ q ∈ K, ∀ o u : G, store p o = store q u → o = u) ↔
      Set.InjOn Prod.snd K := by
  constructor
  · intro h p hp q hq eq
    have e : store p q.1 = store q p.1 := Prod.ext (add_comm _ _) eq
    exact Prod.ext (h p hp q hq _ _ e).symm eq
  · intro inj p hp q hq o u e
    have a : p = q := inj hp hq (by have he := congrArg Prod.snd e; exact he)
    subst q
    exact add_left_cancel (show p.1 + o = p.1 + u from congrArg Prod.fst e)

/-- The diagonal preparation retains one free group element. -/
theorem differential_read (x : V → G) (i j : V) (g : G) :
    let p := store (g,g) (x i - x j)
    p.1 = RecordOrder.write G i j x g ∧ p.1 - p.2 = x i - x j := by
  simp [store, RecordOrder.write]

variable [Fintype G]

/-- No decoder using the two final registers can handle a larger preparation
set when the written value is arbitrary and independent of the preparation. -/
theorem capacity (K : Finset (G × G))
    (h : ∀ p ∈ K, ∀ q ∈ K, ∀ o u : G, store p o = store q u → o = u) :
    K.card ≤ Fintype.card G := by
  classical
  rw [← Finset.card_image_of_injOn (f := Prod.snd) ((preparation (K : Set (G × G))).mp h)]
  exact Finset.card_le_univ _

def phaseCut (G : Type*) [AddCommGroup G] [Fintype G] (i j : V) :
    FiniteCut (V → G) G (G × G) := ⟨fun x => x i - x j, store⟩

/-- This update is readable on prepared inputs but never merges two memory
states at fixed input. The existing erasure clock therefore records zero. -/
theorem write_without_merge (W : ForwardWhole (V → G)) (i j : V) (p : G × G) (t : ℕ) :
    updateCutTime W (phaseCut G i j) p t = 0 := by
  apply sliceInjective_updateCutTime_eq_zero
  intro o a b e
  exact Prod.ext (add_right_cancel (show a.1 + o = b.1 + o from congrArg Prod.fst e))
    (by have he := congrArg Prod.snd e; exact he)

end Memory

section Width
variable {Cell V : Type*} {flow : Hinge.Flow Cell}

/-- Each cell indexes a distinct overlap query. All subsets are readable,
all phase assignments allowed, and comparison of stamps is componentwise. -/
theorem order_width (cover : flow.scaling.recordCells ≤ (flow.record.card : ℝ))
    (E : PairKnowledge.Family V ↥flow.record) {d : ℕ}
    (stamp : Set ↥flow.record → Fin d → ℝ)
    (exactOrder : ∀ A B, (∀ k, stamp A k ≤ stamp B k) ↔
      PairKnowledge.determines E RelationOnly.pair A B) :
    flow.scaling.Re ^ ((9:ℝ)/4) ≤ (d:ℝ) := by
  have hw : flow.record.card ≤ d := by
    simpa using PairKnowledge.minimum E stamp exactOrder
  exact (Hinge.record_card_ge_re_nine_fourths _ _ cover).trans (by exact_mod_cast hw)

/-- Under H1, the full query order cannot be represented in Re² coordinates
above unit Reynolds number. Nothing requires a fluid to expose that order. -/
theorem square_insufficient (h : Hinge.H1 flow) (hr : 1 < flow.scaling.Re)
    (E : PairKnowledge.Family V ↥flow.record) {d : ℕ}
    (hd : (d:ℝ) ≤ flow.scaling.Re ^ (2:ℕ)) (stamp : Set ↥flow.record → Fin d → ℝ) :
    ¬ (∀ A B, (∀ k, stamp A k ≤ stamp B k) ↔
      PairKnowledge.determines E RelationOnly.pair A B) := by
  intro exactOrder
  have b := (order_width (flow := flow) h.record_resolves_kolmogorov E stamp exactOrder).trans hd
  rw [← Real.rpow_natCast] at b
  exact (not_lt_of_ge b) (Real.rpow_lt_rpow_of_exponent_lt hr (by norm_num))
end Width


section Compatibility

/-- If the shared oscillator parameter is identified with similarity time,
the velocity conversion forces exponential spatial contrast on return windows.
No division by a possibly vanishing rate is used. -/
theorem forced_contrast {W : ℝ → Space → Space} {P : ℝ} {R : Space ≃ₗᵢ[ℝ] Space}
    (profile : ProfileClock.Profile W P R)
    {ω x : BeatClock.State} (band : BeatClock.Band ω x)
    (V : ℝ → Space → Space)
    (law : ∀ s : ℝ, 0 ≤ s → ∀ y : Space,
      BeatClock.rate (BeatClock.flow ω s x) •
        V (BeatClock.area ω x s) (LocalProfile.radius s • y) = LocalProfile.radius s • W s y) :
    ∃ a δ c D : ℝ, 0 < δ ∧ δ ≤ P ∧ 0 < c ∧ 0 < D ∧
      ∀ n : ℕ, ∀ s ∈ Set.Icc (a+n*P) (a+n*P+δ), 0 ≤ s →
      ∃ y z : Space, dist y z = LocalProfile.radius s * D ∧
        (c/D) * exp (s-3) * dist y z ≤
          dist (V (BeatClock.area ω x s) y) (V (BeatClock.area ω x s) z) := by
  obtain ⟨a,δ,c,D,hd,hp,hc,hD,win⟩ := ProfileClock.windows profile
  refine ⟨a,δ,c,D,hd,hp,hc,hD,fun n s hs ht => ?_⟩
  obtain ⟨y,z,sep,visible⟩ := win n s hs
  have hr : 0 < LocalProfile.radius s := exp_pos _
  have hq : 0 ≤ BeatClock.rate (BeatClock.flow ω s x) :=
    le_ciInf fun k => BeatClock.read_nonneg _ k
  let f := V (BeatClock.area ω x s)
  let r := LocalProfile.radius s
  have eq := congrArg₂ dist (law s ht y) (law s ht z)
  rw [dist_smul₀,dist_smul₀,Real.norm_of_nonneg hq,Real.norm_of_nonneg hr.le] at eq
  have e : r*c ≤ exp (3-s) * dist (f (r • y)) (f (r • z)) :=
    (mul_le_mul_of_nonneg_left visible hr.le).trans
      (eq.ge.trans (mul_le_mul_of_nonneg_right (BeatClock.envelope band s) dist_nonneg))
  have size : dist (r • y) (r • z) = r*D := by
    rw [dist_smul₀,Real.norm_of_nonneg hr.le,sep]
  refine ⟨r • y,r • z,size,?_⟩
  rw [size, show s-3 = -(3-s) by ring, exp_neg]
  calc
    _ = (r*c)/exp (3-s) := by field_simp
    _ ≤ _ := (div_le_iff₀ (exp_pos _)).mpr (by rw [mul_comm _ (exp (3-s))]; exact e)

/-- For every finite spatial slope bound and every starting parameter, a
later recorded slice violates that bound under the stated identification. -/
theorem late_violation {W : ℝ → Space → Space} {P : ℝ} {R : Space ≃ₗᵢ[ℝ] Space}
    (profile : ProfileClock.Profile W P R)
    {ω x : BeatClock.State} (band : BeatClock.Band ω x)
    (V : ℝ → Space → Space)
    (law : ∀ s : ℝ, 0 ≤ s → ∀ y : Space,
      BeatClock.rate (BeatClock.flow ω s x) •
        V (BeatClock.area ω x s) (LocalProfile.radius s • y) = LocalProfile.radius s • W s y)
    (L S : ℝ) :
    ∃ s : ℝ, S < s ∧ 0 ≤ s ∧ BeatClock.area ω x s ≤ 53/54 ∧
      ∃ y z : Space, L * dist y z <
        dist (V (BeatClock.area ω x s) y) (V (BeatClock.area ω x s) z) := by
  obtain ⟨a,δ,c,D,hd,_,hc,hD,b⟩ := forced_contrast profile band V law
  let B := max (max S 0) (3 + L/(c/D))
  obtain ⟨n,hn⟩ := exists_nat_gt ((B-a)/P)
  have hs : B < a+n*P := by linarith [(div_lt_iff₀ profile.period).mp hn]
  let s : ℝ := a+n*P
  have hS : max S 0 < s := lt_of_le_of_lt (le_max_left _ _) hs
  have h0 : 0 ≤ s := (le_max_right _ _).trans hS.le
  have ht : 3+L/(c/D) < s := lt_of_le_of_lt (le_max_right _ _) hs
  obtain ⟨y,z,e,g⟩ := b n s ⟨le_rfl,by unfold s; linarith⟩ h0
  have hl : L < c/D*exp (s-3) := by
    rw [mul_comm, ← div_lt_iff₀ (by positivity : 0 < c/D)]
    linarith [add_one_le_exp (s-3)]
  have pos : 0 < dist y z := e.symm ▸ mul_pos (exp_pos _) hD
  exact ⟨s,lt_of_le_of_lt (le_max_left _ _) hS,h0,BeatClock.subunit band h0,
    y,z,lt_of_lt_of_le (mul_lt_mul_of_pos_right hl pos) g⟩
/-- Even approximate reconstruction has an error floor. The stamp A can be
arbitrary. On every sufficiently late return window some point misses the
profile by at least ε in similarity units, for any uniformly Lipschitz V.
Only the rate envelope is needed, including at a complete stall. -/
theorem reconstruction_floor {W : ℝ → Space → Space} {P : ℝ} {R : Space ≃ₗᵢ[ℝ] Space}
    (profile : ProfileClock.Profile W P R) :
    ∃ ε a δ : ℝ, 0 < ε ∧ 0 < δ ∧ δ ≤ P ∧
      ∀ L : ℝ, 0 ≤ L → ∃ S : ℝ,
        ∀ (s q t : ℝ) (n : ℕ), S ≤ s → s ∈ Set.Icc (a+n*P) (a+n*P+δ) →
        0 ≤ q → q ≤ exp (3-s) →
        ∀ V : ℝ → Space → Space, (∀ y z, dist (V t y) (V t z) ≤ L * dist y z) →
        ∃ y, LocalProfile.radius s * ε ≤ dist (LocalProfile.radius s • W s y)
          (q • V t (LocalProfile.radius s • y)) := by
  obtain ⟨a,δ,c,D,hd,hp,hc,hD,win⟩ := ProfileClock.windows profile
  refine ⟨c/4,a,δ,by positivity,hd,hp,fun L hL =>
    ⟨3 + (L*D)/(c/2), fun s q t n hs hw hq he V lip => ?_⟩⟩
  obtain ⟨y,z,sep,visible⟩ := win n s hw
  have budget : q * (L*D) ≤ c/2 := by
    have e : (L*D)/(c/2) ≤ exp (s-3) := by linarith [add_one_le_exp (s-3)]
    refine (mul_le_mul_of_nonneg_right he (by positivity : 0 ≤ L*D)).trans ?_
    rw [show 3-s = -(s-3) by ring, exp_neg, inv_mul_le_iff₀ (exp_pos _)]
    exact (div_le_iff₀ (by positivity : 0 < c/2)).mp e
  let r := LocalProfile.radius s
  have hr : 0 < r := exp_pos _
  let F := fun u => q • V t (r • u)
  have close : dist (F y) (F z) ≤ r*(c/2) := by
    unfold F
    rw [dist_smul₀,Real.norm_of_nonneg hq]
    refine (mul_le_mul_of_nonneg_left (lip _ _) hq).trans ?_
    rw [dist_smul₀,Real.norm_of_nonneg hr.le,sep]
    convert mul_le_mul_of_nonneg_left budget hr.le using 1
    ring
  have far : r*c ≤ dist (r • W s y) (r • W s z) := by
    rw [dist_smul₀,Real.norm_of_nonneg hr.le]
    exact mul_le_mul_of_nonneg_left visible hr.le
  by_contra! small
  have sy : dist (r • W s y) (F y) < r*(c/4) := small y
  have sz : dist (r • W s z) (F z) < r*(c/4) := small z
  rw [dist_comm] at sz
  linarith [dist_triangle (r • W s y) (F y) (r • W s z),
    dist_triangle (F y) (F z) (r • W s z)]

end Compatibility

end Unification.RegistrationSpine
#print axioms Unification.RegistrationSpine.preparation
#print axioms Unification.RegistrationSpine.differential_read
#print axioms Unification.RegistrationSpine.capacity
#print axioms Unification.RegistrationSpine.write_without_merge
#print axioms Unification.RegistrationSpine.order_width
#print axioms Unification.RegistrationSpine.square_insufficient
#print axioms Unification.RegistrationSpine.forced_contrast
#print axioms Unification.RegistrationSpine.late_violation
#print axioms Unification.RegistrationSpine.reconstruction_floor
