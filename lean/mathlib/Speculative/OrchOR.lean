import Unification.Metatime
import Unification.Collapse
import Unification.Correspondence

/-!
# Orchestrated objective reduction as a registration model

**Proof.** A periodic reduction model gives a bounded-rate write counter. A dimer
contact graph admits a gauge-invariant triangle. Two characteristic write latencies
give a sharp comparison, and the continuum model gives a separated-record obstruction.

**Physics input.** Diósi (1987, 1989) and Penrose (1996) motivate the lifetime
scale of a superposed mass distribution. Hameroff and Penrose (2014) propose
orchestrated reductions as conscious moments. Tegmark (2000) and Hagan, Hameroff
and Tuszyński (2002) estimate decoherence under different assumptions. Donadi et al.
(2021) constrain a specific parameter-free Diósi–Penrose model via spontaneous
radiation. The Lean model elects to use deterministic thresholds.

**Reading.** This investigation neither endorses nor refutes Orch OR. A tube's
contact graph makes a loop available. A physical law with nonzero separating test
(H1) and a code layer (H2) remain separate inputs. Characteristic-time ordering
and computational limits apply within their stated models.
-/

namespace Speculative.OrchOR

open Unification

open Metatime
open scoped BigOperators ComplexOrder Matrix Matrix.Norms.L2Operator

/-- Physics input (Penrose 1996, Diósi 1987/1989, Hameroff and Penrose 2014).
Two possible mass configurations are indexed by the two coherent branches.
The lifetime scale is used as an exact threshold for idealised identical cycles. -/
structure ORProcess (Configuration : Type*) where
  /-- The mass configurations of the two branches (Penrose 1996). -/
  mass : Fin 2 → Configuration
  /-- The branches carry distinct mass configurations (Penrose 1996). -/
  distinct_mass : mass 0 ≠ mass 1
  /-- Complex amplitudes of the coherent branches (Hameroff and Penrose 2014). -/
  amplitude : Fin 2 → ℂ
  /-- Both branches participate in the superposition (Hameroff and Penrose 2014). -/
  amplitude_ne_zero : ∀ i, amplitude i ≠ 0
  /-- The two branch probabilities sum to one (standard quantum mechanics). -/
  amplitude_normalized : ∑ i, Complex.normSq (amplitude i) = 1
  /-- Gravitational self-energy of the difference of mass distributions (Penrose 1996). -/
  energy : ℝ
  /-- The model applies to a positive gravitational self-energy (Penrose 1996). -/
  energy_pos : 0 < energy
  /-- Reduced Planck constant in the lifetime relation (Penrose 1996). -/
  hbar : ℝ
  /-- The reduced Planck constant is positive (Penrose 1996). -/
  hbar_pos : 0 < hbar
  /-- Characteristic lifetime of a superposition (Penrose 1996). -/
  lifetime : ℝ
  /-- Diósi–Penrose timescale taken as an equality in this model (Penrose 1996). -/
  lifetime_eq : lifetime = hbar / energy

variable {Configuration : Type*} (P : ORProcess Configuration)

/-- Proof. Positive energy and reduced Planck constant give a positive lifetime. -/
theorem lifetime_pos : 0 < P.lifetime := by
  rw [P.lifetime_eq]
  exact div_pos P.hbar_pos P.energy_pos

/-- Model definition. Identical reduction cycles restart immediately at fixed energy.
Time zero is the initialisation, and the first reduction occurs at one lifetime. -/
noncomputable def reductionTime (n : ℕ) : ℝ := n * P.lifetime

/-- Proof. Clipped elapsed time in lifetime units gives a bounded-rate clock.
Reading. The real-valued work between integer thresholds is bookkeeping for the
model; the observer reads the completed writes. -/
noncomputable def clock : RegisteredClock where
  work t := max 0 t * (P.energy / P.hbar)
  work_nonneg t := mul_nonneg (le_max_left _ _) (div_pos P.energy_pos P.hbar_pos).le
  work_mono _ _ h := mul_le_mul_of_nonneg_right (max_le_max_left 0 h)
    (div_pos P.energy_pos P.hbar_pos).le
  ownTime := id
  time_mono := monotone_id
  channel := ⟨P.energy / P.hbar, div_pos P.energy_pos P.hbar_pos⟩
  rate_bound s t h := by
    change max 0 t * (P.energy / P.hbar) - max 0 s * (P.energy / P.hbar) ≤
      (P.energy / P.hbar) * (t - s)
    rw [← sub_mul, mul_comm (P.energy / P.hbar)]
    apply mul_le_mul_of_nonneg_right _ (div_pos P.energy_pos P.hbar_pos).le
    rcases le_total t 0 with ht | ht
    · rw [max_eq_left ht, max_eq_left (h.trans ht), sub_self]
      exact sub_nonneg.mpr h
    · rw [max_eq_right ht]
      exact sub_le_sub_left (le_max_right 0 s) t

/-- Proof. The reciprocal of the lifetime is the channel's rate bound. -/
theorem clock_rate : (clock P).channel.rate = 1 / P.lifetime := by
  change P.energy / P.hbar = 1 / P.lifetime
  rw [P.lifetime_eq, one_div_div]

/-- Proof. An index appears in the counter precisely when its reduction has occurred. -/
theorem reduction_completed (t : ℝ) (n : ℕ) (hn : 0 < n) :
    n ≤ (clock P).count t ↔ reductionTime P n ≤ t := by
  change n ≤ ⌊max 0 t * (P.energy / P.hbar)⌋₊ ↔ (n : ℝ) * P.lifetime ≤ t
  rw [Nat.le_floor_iff (mul_nonneg (le_max_left _ _) (div_pos P.energy_pos P.hbar_pos).le)]
  change (n : ℝ) ≤ max 0 t * (clock P).channel.rate ↔ _
  rw [clock_rate P, mul_one_div, le_div_iff₀ (lifetime_pos P)]
  have hp : 0 < (n : ℝ) * P.lifetime :=
    mul_pos (Nat.cast_pos.mpr hn) (lifetime_pos P)
  rw [le_max_iff]
  exact or_iff_right (not_le.mpr hp)

/-- Model definition. Count positive reduction indices with event times at most `t`. -/
def CompletedReductions (t : ℝ) : Set ℕ :=
  {n | 0 < n ∧ reductionTime P n ≤ t}

/-- Proof. The cardinality of the completed reductions is the registered time. -/
theorem registered_time_eq_reduction_count (t : ℝ) :
    (CompletedReductions P t).ncard = (clock P).count t := by
  have heq : CompletedReductions P t = ↑(Finset.Ioc 0 ((clock P).count t)) := by
    ext n
    simp only [CompletedReductions, Set.mem_ofPred_eq, Finset.mem_coe, Finset.mem_Ioc]
    exact and_congr_right (fun hn => (reduction_completed P t n hn).symm)
  rw [heq, Set.ncard_coe_finset, Nat.card_Ioc, Nat.sub_zero]

/-- Proof. The counter is constant from the current reduction through the
half-open interval ending at the next reduction, including the initial cycle. -/
theorem count_between_reductions (n : ℕ) {t : ℝ}
    (hstart : reductionTime P n ≤ t) (hend : t < reductionTime P (n + 1)) :
    (clock P).count t = n := by
  have hlo : n ≤ (clock P).count t := by
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · exact Nat.zero_le _
    · exact (reduction_completed P t n hn).mpr hstart
  have hhi : ¬ n + 1 ≤ (clock P).count t := fun h =>
    (not_le.mpr hend) ((reduction_completed P t (n + 1) (by omega)).mp h)
  omega

/-- Physics input (Hameroff and Penrose 2014). A conscious moment is assigned only
to an orchestrated reduction. Which reductions are conscious is left open. -/
structure Orchestration (P : ORProcess Configuration) where
  /-- Moments designated as conscious (Hameroff and Penrose 2014). -/
  conscious : ℝ → Prop
  /-- Each such moment coincides with a positive reduction index (Hameroff and Penrose 2014). -/
  at_reduction : ∀ t, conscious t → ∃ n : ℕ, 0 < n ∧ reductionTime P n = t

/-- Proof. A conscious moment is a completed write at its event time, detected
in every observation window ending there and starting strictly earlier. -/
theorem conscious_moment_is_write (O : Orchestration P) {t : ℝ} (ht : O.conscious t) :
    ∃ n : ℕ, reductionTime P n = t ∧ ∀ s < t, n ∈ (clock P).writes s t := by
  obtain ⟨n, hn, rfl⟩ := O.at_reduction t ht
  refine ⟨n, rfl, fun s hs => Finset.mem_Ioc.mpr ⟨?_, ?_⟩⟩
  · exact lt_of_not_ge (fun h => (not_le.mpr hs) ((reduction_completed P s n hn).mp h))
  · exact (reduction_completed P _ n hn).mpr le_rfl

/-- A coherent segment uses the Hamiltonian of the closed quantum system between
reductions (Hameroff and Penrose 2014). It may be restricted to any closed
subinterval before the next write. -/
structure UnitarySegment (ι : Type*) [Fintype ι] where
  /-- Hamiltonian for Schrödinger evolution (Hameroff and Penrose 2014). -/
  H : Matrix ι ι ℂ
  /-- Self-adjointness makes the propagator unitary (standard quantum mechanics). -/
  hermitian : H.IsHermitian
  /-- Initial density for the segment (standard quantum mechanics). -/
  initial : Matrix ι ι ℂ
  /-- Positivity of a density (standard quantum mechanics). -/
  positive : initial.PosSemidef
  /-- Normalization of a density (standard quantum mechanics). -/
  trace_one : initial.trace = 1

/-- Model definition. The von Neumann orbit of one coherent segment. -/
noncomputable def UnitarySegment.state {ι : Type*} [Fintype ι] [DecidableEq ι]
    (S : UnitarySegment ι) (hbar t : ℝ) : Matrix ι ι ℂ :=
  let U := Quantum.propagator S.H hbar t
  U * S.initial * Uᴴ

/-- Proof. The coherent segment stays a density, and every time on the subarc
has count `n`. If the subarc has positive displacement and the whole passes
the H1 separating test, `metatime_necessary` finds silent change and rules out
a complete write-only parameter. Physics input. The segment must exhibit
displacement.
Reading. A stationary density supplies no witness of silent change. -/
theorem unitary_segment_is_silent {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] (S : UnitarySegment ι)
    {W : CodeShadow.SliceTriple κ ℝ} (hW : CodeShadow.HasTriangleContent W)
    (n : ℕ) {a b : ℝ} (hab : a < b) (hstart : reductionTime P n ≤ a)
    (hend : b < reductionTime P (n + 1))
    (hne : S.state P.hbar (a - reductionTime P n) ≠
      S.state P.hbar (b - reductionTime P n)) :
    let x := fun t => S.state P.hbar (t - reductionTime P n)
    (∀ t, (x t).PosSemidef ∧ (x t).trace = 1) ∧
      (∀ t ∈ Set.Icc a b, (clock P).count t = n) ∧
      SilentChange x (clock P) ∧ (∀ p, Complete x p → ¬ Registered (clock P) p) := by
  intro x
  have horbit : Continuous (S.state P.hbar) :=
    continuous_iff_continuousAt.mpr fun t =>
      (Quantum.unitary_orbit_deriv S.hermitian S.initial P.hbar t).continuousAt
  have hc : Continuous x := horbit.comp (continuous_id.sub continuous_const)
  have hm := metatime_necessary hW x (clock P) hab hc.continuousOn hne
  exact ⟨fun t => Quantum.propagator_preserves_density S.hermitian S.positive S.trace_one
    P.hbar (t - reductionTime P n),
    fun _ ht => count_between_reductions P n (hstart.trans ht.1) (ht.2.trans_lt hend),
    hm.silent, hm.necessary⟩

/-- Model definition. A dimer is a protofilament index and a signed axial row. -/
abbrev Dimer := Fin 13 × ℤ

/-- Model definition. Shift the axial monomer index by the three-start seam
offset, then project to the dimer row on the other side. -/
def seamTarget (row : ℤ) (subunit : Fin 2) : ℤ := (2 * row + (subunit.val : ℤ) + 3) / 2

/-- Model definition. Directed steps in the dimer graph. The 13-protofilament,
three-start B-lattice has an A-type seam (Katsuki, Drummond and Cross 2014). At the seam
the monomer index rises by three, so monomers `2k` and `2k+1` contact dimers
`k+1` and `k+2` on the other side. Interior edges keep the same dimer index. -/
def forwardContact (a b : Dimer) : Prop :=
  (a.1 = b.1 ∧ b.2 = a.2 + 1) ∨
  (b.1.val = a.1.val + 1 ∧ b.2 = a.2) ∨
  (a.1 = 12 ∧ b.1 = 0 ∧ ∃ subunit : Fin 2, b.2 = seamTarget a.2 subunit)

/-- Model definition. The coupling graph admits either direction of each contact. -/
def coupled (a b : Dimer) : Prop := forwardContact a b ∨ forwardContact b a

/-- Proof. Two seam contacts from one dimer meet two consecutive dimers of PF 0. -/
theorem seam_triangle (k : ℤ) :
    let a : Dimer := (12, k)
    let b : Dimer := (0, k + 1)
    let c : Dimer := (0, k + 2)
    a ≠ b ∧ b ≠ c ∧ c ≠ a ∧ coupled a b ∧ coupled b c ∧ coupled c a := by
  dsimp
  refine ⟨?_, ?_, ?_, Or.inl (Or.inr (Or.inr ⟨rfl, rfl, ⟨0, ?_⟩⟩)),
    Or.inl (Or.inl ⟨rfl, by omega⟩), Or.inr (Or.inr (Or.inr ⟨rfl, rfl, ⟨1, ?_⟩⟩))⟩
  · intro h
    exact (by decide : (12 : Fin 13) ≠ 0) (congrArg Prod.fst h)
  · intro h
    have h' := congrArg Prod.snd h
    dsimp at h'
    omega
  · intro h
    exact (by decide : (0 : Fin 13) ≠ 12) (congrArg Prod.fst h)
  · simp [seamTarget]
    omega
  · simp [seamTarget]
    omega

/-- Proof. On the three ordered vertices of the seam loop, two assignments
agree on every diagonal and two-cycle record but differ on the clock-invariant
oriented triangle. On at most two parts invariant polynomials agree whenever
all their short-loop records agree, by `Collapse.triangle_needs_three_parts`.
Reading. This is information available on the graph. Realisation by physical
couplings, and a nonzero tensor separating test for their law, require evidence. -/
theorem triangle_exceeds_pair_records :
    (∃ X Y : Clocks.PairData (Fin 3) ℂ,
      Collapse.loopRecords X = Collapse.loopRecords Y ∧
      Clocks.triangle X 0 1 2 ≠ Clocks.triangle Y 0 1 2 ∧
      ∀ u : Clocks.ClockShift (Fin 3) ℂ,
        Clocks.triangle (Clocks.shiftAction u Y) 0 1 2 = Clocks.triangle Y 0 1 2) ∧
    (∀ {k : ℕ}, k ≤ 2 → ∀ {p : Collapse.PairPolynomial k}, Collapse.PhaseInvariant p →
      ∀ X Y : Clocks.PairData (Fin k) ℂ, Collapse.loopRecords X = Collapse.loopRecords Y →
        MvPolynomial.eval (fun e => X e.1 e.2) p = MvPolynomial.eval (fun e => Y e.1 e.2) p) := by
  constructor
  · let X : Clocks.PairData (Fin 3) ℂ := fun _ _ => 1
    let Y : Clocks.PairData (Fin 3) ℂ :=
      fun i j => if (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) then -1 else 1
    refine ⟨X, Y, ?_, ?_, fun u => Clocks.triangle_shiftAction u Y 0 1 2⟩
    · funext e
      obtain ⟨i, j⟩ := e
      fin_cases i <;> fin_cases j <;> norm_num [Collapse.loopRecords, Clocks.twoCycle, X, Y]
    · norm_num [Clocks.triangle, X, Y]
  · intro k hk p hp X Y heq
    obtain ⟨q, hq⟩ := Collapse.triangle_needs_three_parts hk hp
    rw [hq X, hq Y, heq]

/-- Physics input. Tegmark (2000) models a coherence timescale. The idealised
race adds a deterministic first environment write at that timescale. This
identification is an extra registration hypothesis, with no stochastic claim. -/
structure Environment where
  /-- Effective decoherence rate, the reciprocal of the coherence time (Tegmark 2000). -/
  gamma : ℝ
  /-- A finite positive coherence time (Tegmark 2000). -/
  gamma_pos : 0 < gamma
  /-- Time of the first resolved environment record (registration model). -/
  firstWrite : ℝ
  /-- The coherence time of Tegmark (2000) is used as a hard write threshold (model input). -/
  write_at_decoherence : firstWrite = 1 / gamma

/-- Proof. The first-write race has an environment-first regime, an OR-first
regime, and an exact tie. The OR-first boundary is `gamma * hbar < energy`.
Reading. Compare the viscous Zeitlin model in
`Correspondence.ViscousZeitlinFluid.viscosity_decoheres`, where positive damping
can reduce purity. Here the competing clock is environmental registration and
the dimensionless damping budget is `gamma * lifetime`. -/
theorem first_write_race (D : Environment) :
    (D.firstWrite < reductionTime P 1 ↔ 1 < D.gamma * P.lifetime) ∧
    (reductionTime P 1 < D.firstWrite ↔ D.gamma * P.hbar < P.energy) ∧
    (reductionTime P 1 < D.firstWrite ↔ D.gamma * P.lifetime < 1) ∧
    (D.firstWrite = reductionTime P 1 ↔ D.gamma * P.lifetime = 1) := by
  have he : reductionTime P 1 = P.lifetime := by simp [reductionTime]
  have hlt : (P.lifetime < 1 / D.gamma) ↔ D.gamma * P.lifetime < 1 :=
    lt_div_iff₀' D.gamma_pos
  have hgt : (1 / D.gamma < P.lifetime) ↔ 1 < D.gamma * P.lifetime :=
    div_lt_iff₀' D.gamma_pos
  have ht : (1 / D.gamma = P.lifetime) ↔ D.gamma * P.lifetime = 1 := by
    rw [div_eq_iff D.gamma_pos.ne', mul_comm, eq_comm]
  rw [he, D.write_at_decoherence]
  refine ⟨hgt, hlt.trans ?_, hlt, ht⟩
  rw [P.lifetime_eq, ← mul_div_assoc, div_lt_iff₀ P.energy_pos, one_mul]

/-- Proof. If the whole already satisfies H2 and the damping budget is below
one, OR comes first and the H2 shadow update preserves its triangle content.
Physics input. Identifying the actual reduction with this shadow update is a
separate modelling choice. Reading. A low damping budget alone supplies neither
the H1 law nor the H2 code. -/
theorem protected_shadow_write {Cell State Shadow Record : Type*}
    [PseudoMetricSpace State] [AddCommGroup State] [Module ℝ State]
    [AddCommGroup Shadow] [Module ℝ Shadow] [Module.Finite ℝ Shadow]
    {system : Hinge.IntelligentSystem Cell State Shadow} (h2 : Hinge.H2 system)
    (D : Environment) (hbudget : D.gamma * P.lifetime < 1)
    (write : Shadow → Record → Record) (x : State) (record : Record) :
    reductionTime P 1 < D.firstWrite ∧
      CodeShadow.HasTriangleContent
        (CodeShadow.shadowRegisterStep h2.toCodeShadowLayer write x
          (Triads.nsSlicesR system.flow.trunc, record)).1 :=
  ⟨(first_write_race P D).2.2.1.mpr hbudget,
    CodeShadow.whole_survives_shadow_step h2.toCodeShadowLayer write x
      _ record h2.whole_hasTriangleContent⟩

/-- Proof. The continuum fluid law has no finite separated-product record, and
for any duration bound there is a truncation whose faithful separated recording
at the OR rate exceeds that bound.
Reading. This concerns finite records of a specified continuum law. It proves
neither noncomputability of OR nor Penrose's Gödelian claim. -/
theorem or_record_limit (Tmax : ℝ) :
    (∀ r : ℕ, ¬ InfiniteWhole.HasBorderRankLe r InfiniteWhole.fullSymTriadLaw) ∧
    ∃ T : Triads.Truncation, ∀ (cells : ℕ) (duration : ℝ),
      InfiniteWhole.HasBorderRankLe cells (InfiniteWhole.truncSymTriadLaw T) →
      (cells : ℝ) ≤ (P.energy / P.hbar) * duration → Tmax < duration :=
  ⟨InfiniteWhole.fullSymTriadLaw_no_finite_borderRank,
    InfiniteWhole.continuum_measurement_time_unbounded (clock P).channel Tmax⟩

/-! **Scale TODO.** Physics input. Hameroff, Bandyopadhyay and Lauretta (2026)
propose nested microtubule resonances. Proof status. The nested-clock
`Unification.Scale` module is absent in this worktree.
Reading. A future bridge can test whether commensurate oscillations yield
a shared period. Excluding that period from the protected regime would require
a separate premise connecting periodicity to environmental registration. -/

end Speculative.OrchOR

#print axioms Speculative.OrchOR.lifetime_pos
#print axioms Speculative.OrchOR.clock_rate
#print axioms Speculative.OrchOR.reduction_completed
#print axioms Speculative.OrchOR.registered_time_eq_reduction_count
#print axioms Speculative.OrchOR.count_between_reductions
#print axioms Speculative.OrchOR.conscious_moment_is_write
#print axioms Speculative.OrchOR.unitary_segment_is_silent
#print axioms Speculative.OrchOR.seam_triangle
#print axioms Speculative.OrchOR.triangle_exceeds_pair_records
#print axioms Speculative.OrchOR.first_write_race
#print axioms Speculative.OrchOR.protected_shadow_write
#print axioms Speculative.OrchOR.or_record_limit
