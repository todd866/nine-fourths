import Unification.RegistrationHeat.EntropyFirstLaw
import Unification.RegistrationHeat.EntangledMemory
import Unification.CondensationAxis
import Unification.StationaryWholeClock

/-!
# The fold as thermodynamics defined from the inside

Section Y of `docs/archive/REGISTRATION_HEAT_LOG.md`; premises 21 and 22 of `docs/ONTOLOGY.md`.

**Rungs.** §1–§2: a finite cut of the prime system, the primes of a finite set `S`, each prime
oscillator's occupation at most `N` (`Config S N`), a density matrix on `ℂ^{Config S N}`. The limits
`N → ∞` and `S →` all primes are taken only for the diagonal weights (§1b), never for the operator
algebra. §3: a finite whole `ℂ^ι ⊗ ℂ^M` of an inside and an outside. §4: the horizon ledger of
`EntropyFirstLaw` (§4 there). The ontology's modes are infinite-dimensional; nothing here proves a
statement about the type III algebra of the whole (`ModularTime`: type III needs infinite
dimension).

**§1. The first fold is a temperature, and the record's time is the other half of the same
variable.** For energies `E` on a finite set of configurations, `gibbs E β` is the cut's state
`ρ_β = e^{−βH}/Z(β)`, `H = diag(E)` (`ham`). THEOREMS:
* `modHam_gibbs`: its own generator (`ModularFlow.modHam`, `K = −ln ρ`) is `K = βH + ln Z(β)`.
* `recordFlow_gibbs`: its own flow (`ModularFlow.recordFlow`, built from the state alone) at
  parameter `τ` is the oscillators' reversible flow `α^H_z(A) = e^{izH} A e^{−izH}` (`oscFlow`,
  `oscFlow_eq_exp`) at `z = βτ`.
* `kms_gibbs`: `tr(ρ_β A α^H_{z+iβ}(B)) = tr(ρ_β α^H_z(B) A)`: correlations continue across the strip
  of width `β` in the oscillators' parameter; `kms_period_iff`: for nonconstant `E` and `β ≠ 0` the
  KMS identity at `iθ` holds exactly when `θ = β`. The width is the state's, not chosen.
* `fold_mul_flow`: at `s = β + it`, `e^{−sH} = Z(β) ρ_β · e^{−itH}`; `cpartition_eq`:
  `Z(β + it) = Z(β) tr(ρ_β e^{−itH})`. The real part of `s` is the state (the fold, the measurement
  axis of `CondensationAxis`), the imaginary part the oscillators' reversible flow (the resonance
  axis).

§1b, the prime cut (`Config S N`, `cutEnergy`, `level`). THEOREMS:
`cutEnergy_eq_log_level` (energy `= log n`); `partition_cut` and `cpartition_cut` (the truncated
Euler product, real and complex `s`); `cweight_mode` (each Euler term is the occupation weight
`CondensationAxis.occupation` times a power of the prime's phase factor
`PrimeOrbitStates.rotation`); `phase_cut` (`e^{−itH}` turns level `n` by `n^{−it}`); `prob_cut` (the
cut's state is a product over primes, at every `β`); `truncMode_tendsto`, `partition_cut_tendsto`
(`N → ∞`, `β > 0`); `groundWeight_bounded_iff` (`S →` all primes: the empty configuration's weight
stays bounded below uniformly in `S` exactly when `β > 1`, the bound being `1/ζ(β)`; for `0 < β ≤ 1`
reading more primes drives it to `0`).
`fold_is_temperature` is the capstone: on a prime cut, the record's own flow is the oscillators'
flow at rate `β`, the KMS period in the oscillators' parameter is exactly `β`, and the cuts' limit
exists exactly where the whole splits into prime oscillators (`CondensationAxis.splits_iff`).

**§2. Information is energy locked into a configuration.** The library's API supports entropies
and relative entropies of states, so information is taken as the entropy deficit from the
unfolded state `ρ₀` (`β = 0`, `unfolded`): `info E σ = S(ρ₀) − S(σ)`; the locked energy is
`locked E σ = ⟨H⟩₀ − ⟨H⟩_σ`. THEOREMS:
* `first_law_gibbs`: `S(σ) − S(ρ_β) = β (⟨H⟩_σ − ⟨H⟩_β) − D(σ ‖ ρ_β)` for every state `σ`
  (`EntropyFirstLaw.first_law` with `modEnergy_gibbs`).
* `info_eq_relEnt`: `I(σ) = D(σ ‖ ρ₀)`.
* `info_eq_locked`, `info_bits`: `I(ρ_β) = β L(ρ_β) − D(ρ₀ ‖ ρ_β)`, and in bits
  `I/ln 2 = β L/ln 2 − D(ρ₀ ‖ ρ_β)/ln 2`; `info_le_locked`: `I ≤ β L`.
* `gibbs_eq_unfolded_iff`, `info_eq_zero_iff`: `I(ρ_β) = 0` exactly when `β = 0` or the energy does
  not distinguish configurations.
* `hasDerivAt_meanE`, `hasDerivAt_entropy`, `hasDerivAt_info_locked`: `d⟨H⟩/dβ = −Var(H)`,
  `dS/dβ = β d⟨H⟩/dβ`, so `dI/dβ = β dL/dβ` with `dL/dβ = Var(H) ≥ 0` (`varE_nonneg`): along the
  cut's states each unit of energy locked produces `β` nats of information.
What is identity and what is content: `first_law_gibbs`, `info_eq_relEnt` and `dS = β dE` are
identities of the exponential family (definitions and `ρ_β = e^{−K}`). The content is the sign
(`info_le_locked`, Klein's inequality) and `info_eq_zero_iff` (no fold, no information).

**§3. Outside-blind, inside-defined.** An inside `ℂ^ι` and an outside `ℂ^M` in any joint state
(`EntangledMemory.EntangledHistory`: unitaries and registrations inside). THEOREMS:
* `trSys_kraus`: no Kraus family acting inside changes the outside's state (COMPARISON: the
  no-signalling theorem). `outside_blind`: every function of the outside's state is constant along
  every inside history.
* `two_wholes`: for any outside state `τ`, two wholes whose outside states are `τ` at every step;
  in one the inside (qubit × bath) registers its qubit by copying it into its own bath, so the
  qubit gains `ln 2` (one bit) and the bath's entropy gains `ln 2` (read with Clausius as the heat
  `k_B T ln 2` at the bath's `T`); in the other the inside never changes. `no_outside_count`: no function of the outside's state changes
  by the bath entropy the inside paid.
* `inside_cost`: the entropy an inside step produces is `D(ρ' ‖ Pρ')` for the inside's own state
  `ρ'`, computed from the inside's history alone. The inside's temperature is fixed by its own state
  (`ModularFlow.kms_iff`); its entropy production by its own first law (`EntropyFirstLaw`).
* `mutualInfo_step`: `I_{k+1} − I_k = D(ρ'_in ‖ P ρ'_in) − D(ω'_k ‖ (P ⊗ 1) ω'_k)`;
  `bell_fold_only_in_correlation`: for the Bell pair pinched inside, neither marginal changes and
  `I` falls by exactly `ln 2`. The outside sees an inside fold only through the correlation.

**§4. The horizon.** `lost_eq_inside_first_law`: under `ModularLedger` (NAMED HYPOTHESES
`ticks_are_entropy`, `charge_is_boost`, from `EntropyFirstLaw`), the outside's lost count for a
crossing, in nats, is the horizon record's own modular energy gained less `D(σ_i ‖ ρ)`.

**NAMED HYPOTHESES.** None new. §4 uses `EntropyFirstLaw.ModularLedger`.

**NOT SHOWN.** (i) `I_{k+1} ≤ I_k`, that an inside registration never creates correlation
(COMPARISON: monotonicity of relative entropy under the partial trace, Lindblad–Uhlmann; the Bell
witness shows a strict fall). (ii) That information the outside can extract about the inside is
bounded by `I(in : out)` (COMPARISON: the Holevo bound). (iii) A derivation of `ticks_are_entropy`:
the missing object is a channel that moves a subsystem from the outside into the inside together
with the horizon record's state; `no_outside_count` shows the outside's count cannot include folds
made inside, so such a channel must count only what crosses. (iv) That the KMS states of the
infinite prime system at `β > 1` are the limits of the cuts' states, and their uniqueness for
`β ≤ 1` (COMPARISON: Bost–Connes 1995, cited, not formalised).

COMPARISON (formalisations of known results, no proof uses the citations): §1 is finite-dimensional
Tomita–Takesaki/KMS for the Gibbs state of Julia's primon gas (Julia 1990, Spector 1990), whose
modular flow is the Connes–Rovelli thermal time (1994); §2 is the Gibbs exponential family
(`S = β⟨H⟩ + ln Z`, `dS = β d⟨H⟩`); §3 is no-signalling.
-/

namespace Unification.RegistrationCore.FoldThermo

open MeasurementAsErasure Matrix Filter Unification.RegistrationCore.ModularFlow
  Unification.RegistrationCore.EntropyFirstLaw
open scoped ComplexOrder Topology Kronecker

set_option linter.unusedSectionVars false

noncomputable section

/-! ## §1. A finite cut at inverse temperature `β`: its state, its flow, its strip -/

section Cut

variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]

/-- The weight `e^{−β E(c)}` of configuration `c` of a cut with energies `E`. -/
def weight (E : ι → ℝ) (β : ℝ) (c : ι) : ℝ := Real.exp (-β * E c)

/-- The cut's partition function `Z(β) = Σ_c e^{−β E(c)}`. -/
def partition (E : ι → ℝ) (β : ℝ) : ℝ := ∑ c, weight E β c

theorem weight_pos (E : ι → ℝ) (β : ℝ) (c : ι) : 0 < weight E β c := Real.exp_pos _

theorem partition_pos (E : ι → ℝ) (β : ℝ) : 0 < partition E β :=
  Finset.sum_pos (fun c _ => weight_pos E β c) Finset.univ_nonempty

/-- The Gibbs weight `p_β(c) = e^{−β E(c)}/Z(β)`. -/
def prob (E : ι → ℝ) (β : ℝ) (c : ι) : ℝ := weight E β c / partition E β

theorem prob_pos (E : ι → ℝ) (β : ℝ) (c : ι) : 0 < prob E β c :=
  div_pos (weight_pos E β c) (partition_pos E β)

theorem sum_prob (E : ι → ℝ) (β : ℝ) : ∑ c, prob E β c = 1 := by
  simp only [prob, ← Finset.sum_div]
  exact div_self (partition_pos E β).ne'

/-- The cut's energy operator `H = diag(E)`. -/
def ham (E : ι → ℝ) : Matrix ι ι ℂ := diagonal fun c => ((E c : ℝ) : ℂ)

/-- The **state of the cut at inverse temperature `β`**: `ρ_β = e^{−βH}/Z(β)`, diagonal in the
configuration basis. -/
def gibbs (E : ι → ℝ) (β : ℝ) : DensityMatrix ι where
  mat := diagonal fun c => ((prob E β c : ℝ) : ℂ)
  posSemidef :=
    (posDef_diagonal_iff.mpr fun c => Complex.zero_lt_real.mpr (prob_pos E β c)).posSemidef
  trace_eq_one := by
    rw [trace_diagonal, ← Complex.ofReal_sum, sum_prob, Complex.ofReal_one]

theorem gibbs_faithful (E : ι → ℝ) (β : ℝ) : Faithful (gibbs E β) :=
  posDef_diagonal_iff.mpr fun c => Complex.zero_lt_real.mpr (prob_pos E β c)

/-- The spectral calculus of `ρ_β` acts entrywise on the diagonal. -/
theorem spec_gibbs (E : ι → ℝ) (β : ℝ) (g : ℝ → ℂ) :
    spec (gibbs E β) g = diagonal fun c => g (prob E β c) := by
  have h := StationaryWholeClock.spectralMapC_eq_of_unitary_diag (gibbs E β).isHermitian
    (U := 1) (by simp) (by simp) (prob E β) (by simp [gibbs]) g
  change StationaryWholeClock.spectralMapC (gibbs E β).isHermitian g = _
  rw [h]; simp

theorem log_prob (E : ι → ℝ) (β : ℝ) (c : ι) :
    Real.log (prob E β c) = -(β * E c) - Real.log (partition E β) := by
  rw [prob, weight, Real.log_div (Real.exp_pos _).ne' (partition_pos E β).ne', Real.log_exp]
  ring

/-- **THEOREM** (the generator of the cut's own flow). `K = −ln ρ_β = βH + ln Z(β)`. -/
theorem modHam_gibbs (E : ι → ℝ) (β : ℝ) :
    modHam (gibbs E β) =
      (β : ℂ) • ham E + ((Real.log (partition E β) : ℝ) : ℂ) • (1 : Matrix ι ι ℂ) := by
  rw [modHam_eq_spec, spec_gibbs]
  ext c d
  by_cases h : c = d
  · subst h; simp [ham, log_prob]; ring
  · simp [ham, h]

/-- `ρ_β^z = diag(p_β(c)^z)`. -/
theorem modPow_gibbs (E : ι → ℝ) (β : ℝ) (z : ℂ) :
    modPow (gibbs E β) z =
      diagonal fun c => Complex.exp (z * ((Real.log (prob E β c) : ℝ) : ℂ)) := by
  unfold modPow; rw [spec_gibbs]

/-- The phase operator `e^{izH} = diag(e^{iz E(c)})`, `z ∈ ℂ`. -/
def phase (E : ι → ℝ) (z : ℂ) : Matrix ι ι ℂ :=
  diagonal fun c => Complex.exp (Complex.I * z * E c)

/-- The **reversible flow of the oscillators**, `α^H_z(A) = e^{izH} A e^{−izH}`, at complex
parameter `z`. For real `z = t` it is the oscillators' own unitary evolution: configuration `c`
turns at the rate `E(c)`, and nothing is registered. -/
def oscFlow (E : ι → ℝ) (z : ℂ) (A : Matrix ι ι ℂ) : Matrix ι ι ℂ :=
  phase E z * A * phase E (-z)

theorem oscFlow_apply (E : ι → ℝ) (z : ℂ) (A : Matrix ι ι ℂ) (c d : ι) :
    oscFlow E z A c d = Complex.exp (Complex.I * z * ((E c : ℂ) - E d)) * A c d := by
  rw [oscFlow, phase, phase, mul_diagonal, diagonal_mul]
  have : Complex.exp (Complex.I * z * ((E c : ℂ) - E d)) =
      Complex.exp (Complex.I * z * E c) * Complex.exp (Complex.I * -z * E d) := by
    rw [← Complex.exp_add]; ring_nf
  rw [this]; ring

/-- **THEOREM**. `oscFlow` is the Heisenberg flow generated by `H`:
`α^H_z(A) = exp(izH) A exp(−izH)`. -/
theorem oscFlow_eq_exp (E : ι → ℝ) (z : ℂ) (A : Matrix ι ι ℂ) :
    oscFlow E z A = NormedSpace.exp ((Complex.I * z) • ham E) * A *
      NormedSpace.exp ((-(Complex.I * z)) • ham E) := by
  have hexp : ∀ w : ℂ, NormedSpace.exp (w • ham E) =
      diagonal fun c => Complex.exp (w * E c) := by
    intro w
    rw [ham, ← diagonal_smul, Matrix.exp_diagonal]
    congr 1; funext c
    simp [Complex.exp_eq_exp_ℂ]
  rw [hexp, hexp, oscFlow, phase, phase]
  congr 3
  funext c; congr 1; ring

/-- **THEOREM** (the record's own flow is the oscillators' flow at rate `β`). The modular flow
of `ρ_β` at parameter `τ` (`ModularFlow.recordFlow`, built from the state alone) is the
oscillators' reversible flow at parameter `β τ`. -/
theorem recordFlow_gibbs (E : ι → ℝ) (β : ℝ) (τ : ℂ) (A : Matrix ι ι ℂ) :
    recordFlow (gibbs E β) τ A = oscFlow E (β * τ) A := by
  ext c d
  rw [recordFlow, modPow_gibbs, modPow_gibbs, mul_diagonal, diagonal_mul, oscFlow_apply,
    log_prob, log_prob, mul_right_comm, ← Complex.exp_add]
  congr 2
  push_cast; ring

/-- **THEOREM** (KMS in the oscillators' parameter: the strip has width `β`). For `β ≠ 0`, every
correlation of the cut's state continued from `z` to `z + iβ` satisfies
`tr(ρ_β A α^H_{z+iβ}(B)) = tr(ρ_β α^H_z(B) A)`. -/
theorem kms_gibbs (E : ι → ℝ) {β : ℝ} (hβ : β ≠ 0) (z : ℂ) (A B : Matrix ι ι ℂ) :
    ((gibbs E β).mat * A * oscFlow E (z + β * Complex.I) B).trace =
      ((gibbs E β).mat * oscFlow E z B * A).trace := by
  have h := kms_shifted (gibbs_faithful E β) (z / β) A B
  have hβc : (β : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hβ
  rw [recordFlow_gibbs, recordFlow_gibbs] at h
  have e1 : (β : ℂ) * (z / β + Complex.I) = z + β * Complex.I := by field_simp
  have e2 : (β : ℂ) * (z / β) = z := by field_simp
  rwa [e1, e2] at h

/-- A state whose diagonal is not constant is not maximally mixed. -/
theorem ew_ne_of_diag_ne {ρ : DensityMatrix ι} {c d : ι} (h : ρ.mat c c ≠ ρ.mat d d) :
    ∃ i j, ew ρ i ≠ ew ρ j := by
  by_contra hne
  push Not at hne
  apply h
  have hs : ρ.mat = ((ew ρ c : ℝ) : ℂ) • (1 : Matrix ι ι ℂ) := by
    rw [mat_eq_spec, ← spec_one ρ, spec_smul]
    exact spec_congr ρ fun i => by rw [hne i c, mul_one]
  rw [hs]; simp

theorem prob_ne (E : ι → ℝ) {β : ℝ} (hβ : β ≠ 0) {c d : ι} (hE : E c ≠ E d) :
    prob E β c ≠ prob E β d := by
  intro h
  rw [prob, prob, div_left_inj₀ (partition_pos E β).ne', weight, weight] at h
  have := Real.exp_injective h
  exact hE (mul_left_cancel₀ (neg_ne_zero.mpr hβ) this)

/-- **THEOREM** (the width of the strip is fixed by the state). For `β ≠ 0` and an energy that is
not constant, the KMS identity at imaginary oscillator parameter `iθ` holds for all observables
exactly when `θ = β`. The fold's `β` is not chosen; it is the period of the cut's own flow. -/
theorem kms_period_iff (E : ι → ℝ) {β : ℝ} (hβ : β ≠ 0) (hE : ∃ c d, E c ≠ E d) (θ : ℝ) :
    (∀ A B : Matrix ι ι ℂ, ((gibbs E β).mat * A * oscFlow E ((θ : ℂ) * Complex.I) B).trace =
      ((gibbs E β).mat * B * A).trace) ↔ θ = β := by
  obtain ⟨c, d, hcd⟩ := hE
  have hnt : ∃ i j, ew (gibbs E β) i ≠ ew (gibbs E β) j := by
    refine ew_ne_of_diag_ne (c := c) (d := d) ?_
    simp only [gibbs, diagonal_apply_eq]
    exact fun h => prob_ne E hβ hcd (Complex.ofReal_injective h)
  have hk := kms_iff (gibbs_faithful E β) hnt (θ / β)
  have hβc : (β : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hβ
  have e : (β : ℂ) * (((θ / β : ℝ) : ℂ) * Complex.I) = (θ : ℂ) * Complex.I := by
    push_cast; field_simp
  simp_rw [recordFlow_gibbs, e] at hk
  rw [hk, div_eq_one_iff_eq hβ]

/-- The complex weight `e^{−s E(c)}` at `s ∈ ℂ`. -/
def cweight (E : ι → ℝ) (s : ℂ) (c : ι) : ℂ := Complex.exp (-s * E c)

/-- The cut's partition function at complex `s`: `Z(s) = tr e^{−sH}`. -/
def cpartition (E : ι → ℝ) (s : ℂ) : ℂ := ∑ c, cweight E s c

/-- **THEOREM** (one variable: the fold and the flow). At `s = β + it`,
`e^{−sH} = Z(β) ρ_β · e^{−itH}`: the real part of `s` is the cut's state (the fold), the imaginary
part is the oscillators' reversible flow. -/
theorem fold_mul_flow (E : ι → ℝ) (β t : ℝ) :
    (diagonal fun c => cweight E ((β : ℂ) + t * Complex.I) c) =
      ((partition E β : ℝ) : ℂ) • (gibbs E β).mat * phase E (-t) := by
  rw [gibbs, phase, ← diagonal_smul, diagonal_mul_diagonal]
  congr 1; funext c
  simp only [cweight, Pi.smul_apply, smul_eq_mul, prob, weight]
  have hZ : ((partition E β : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (partition_pos E β).ne'
  push_cast
  rw [mul_div_cancel₀ _ hZ, ← Complex.exp_add]
  congr 1; ring

theorem cpartition_ofReal (E : ι → ℝ) (β : ℝ) :
    cpartition E β = ((partition E β : ℝ) : ℂ) := by
  simp only [cpartition, partition, cweight, weight]
  push_cast; rfl

/-- **THEOREM** (the partition function along the flow is the state's expectation of the flow).
`Z(β + it) = Z(β) · tr(ρ_β e^{−itH})`. -/
theorem cpartition_eq (E : ι → ℝ) (β t : ℝ) :
    cpartition E ((β : ℂ) + t * Complex.I) =
      ((partition E β : ℝ) : ℂ) * ((gibbs E β).mat * phase E (-t)).trace := by
  have h := congrArg Matrix.trace (fold_mul_flow E β t)
  rw [trace_diagonal, Matrix.smul_mul, trace_smul, smul_eq_mul] at h
  exact h

end Cut

/-! ## §1b. The prime cut: primes in `S`, occupations at most `N` -/

section PrimeCut

open Unification.Primes Unification.CondensationAxis

variable (S : Finset Nat.Primes) (N : ℕ)

/-- A configuration of the prime cut: the occupation `c p ≤ N` of the oscillator of each prime
`p ∈ S`. -/
abbrev Config := S → Fin (N + 1)

/-- The energy `Σ_p c_p log p` of a configuration (`Primes.modeEnergy p = log p`). -/
def cutEnergy (c : Config S N) : ℝ := ∑ p, ((c p : ℕ) : ℝ) * modeEnergy p.1

/-- The level of a configuration: the number `n = Π_p p^{c_p}`. -/
def level (c : Config S N) : ℕ := ∏ p, (p.1 : ℕ) ^ (c p : ℕ)

/-- **THEOREM**. The energy of a configuration is `log n` for its level `n`. -/
theorem cutEnergy_eq_log_level (c : Config S N) :
    cutEnergy S N c = Real.log (level S N c : ℝ) := by
  rw [level, Nat.cast_prod, Real.log_prod (fun p _ => by
    have : (0 : ℝ) < (p.1 : ℕ) := Nat.cast_pos.mpr p.1.prop.pos
    exact_mod_cast (pow_pos this _).ne')]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [Nat.cast_pow, Real.log_pow, modeEnergy]

/-- The truncated partition function of one prime oscillator: `Σ_{k ≤ N} e^{−β k log p}`. -/
def truncMode (β : ℝ) (p : Nat.Primes) : ℝ := ∑ k ∈ Finset.range (N + 1), occupation β p k

theorem truncMode_pos (β : ℝ) (p : Nat.Primes) : 0 < truncMode N β p :=
  Finset.sum_pos (fun k _ => Real.exp_pos _) ⟨0, by simp⟩

/-- **THEOREM**. The weight of a configuration is the product of the occupation weights of its
primes (`CondensationAxis.occupation`). -/
theorem weight_cut (β : ℝ) (c : Config S N) :
    weight (cutEnergy S N) β c = ∏ p, occupation β p.1 (c p) := by
  rw [weight, cutEnergy, Finset.mul_sum, Real.exp_sum]
  rfl

/-- **THEOREM** (the truncated Euler product). The cut's partition function is the product over
`p ∈ S` of the truncated single-mode partition functions. -/
theorem partition_cut (β : ℝ) :
    partition (cutEnergy S N) β = ∏ p ∈ S, truncMode N β p := by
  rw [← Finset.prod_coe_sort S, partition]
  simp_rw [weight_cut, truncMode]
  have h : ∀ p : S, ∑ k ∈ Finset.range (N + 1), occupation β p.1 k =
      ∑ k : Fin (N + 1), occupation β p.1 k := fun p =>
    (Fin.sum_univ_eq_sum_range (fun k => occupation β p.1 k) (N + 1)).symm
  simp_rw [h]
  rw [Fintype.prod_sum]

/-- **THEOREM** (the cut's state is a product over primes, at every `β`). The Gibbs weight of a
configuration is the product over `p ∈ S` of the single-oscillator Gibbs weights
`e^{−β c_p log p} / Σ_{k ≤ N} e^{−β k log p}`. -/
theorem prob_cut (β : ℝ) (c : Config S N) :
    prob (cutEnergy S N) β c = ∏ p, occupation β p.1 (c p) / truncMode N β p.1 := by
  rw [prob, weight_cut, partition_cut, ← Finset.prod_coe_sort S, Finset.prod_div_distrib]

/-- The truncated Euler factor at complex `s`: `Σ_{k ≤ N} e^{−s k log p}`. -/
def ctruncMode (s : ℂ) (p : Nat.Primes) : ℂ :=
  ∑ k ∈ Finset.range (N + 1), Complex.exp (-s * ((k : ℝ) * modeEnergy p : ℝ))

/-- **THEOREM** (the truncated Euler product at complex `s`). `tr e^{−sH} = Π_{p ∈ S}
Σ_{k ≤ N} p^{−ks}` (written `e^{−s k log p}`). -/
theorem cpartition_cut (s : ℂ) :
    cpartition (cutEnergy S N) s = ∏ p ∈ S, ctruncMode N s p := by
  rw [← Finset.prod_coe_sort S, cpartition]
  have hw : ∀ c : Config S N, cweight (cutEnergy S N) s c =
      ∏ p, Complex.exp (-s * (((c p : ℕ) : ℝ) * modeEnergy p.1 : ℝ)) := by
    intro c
    rw [cweight, cutEnergy, Complex.ofReal_sum, Finset.mul_sum, Complex.exp_sum]
  simp_rw [hw, ctruncMode]
  have h : ∀ p : S, ∑ k ∈ Finset.range (N + 1),
      Complex.exp (-s * ((k : ℝ) * modeEnergy p.1 : ℝ)) =
      ∑ k : Fin (N + 1), Complex.exp (-s * (((k : ℕ) : ℝ) * modeEnergy p.1 : ℝ)) := fun p =>
    (Fin.sum_univ_eq_sum_range (fun k => Complex.exp (-s * ((k : ℝ) * modeEnergy p.1 : ℝ)))
      (N + 1)).symm
  simp_rw [h]
  rw [Fintype.prod_sum]

/-- **THEOREM** (each term of an Euler factor is a weight times a rotation). At `s = β + it`,
`e^{−s k log p} = e^{−β k log p} · (p^{−it})^k`: the occupation weight
(`CondensationAxis.occupation`, the measurement axis) times the `k`-th power of the prime's phase
factor (`PrimeOrbitStates.rotation`, the resonance axis). -/
theorem cweight_mode (β t : ℝ) (p : Nat.Primes) (k : ℕ) :
    Complex.exp (-((β : ℂ) + t * Complex.I) * ((k : ℝ) * modeEnergy p : ℝ)) =
      (occupation β p k : ℂ) * PrimeOrbitStates.rotation t p ^ k := by
  rw [occupation, PrimeOrbitStates.rotation, ← Complex.exp_nat_mul, Complex.ofReal_exp,
    ← Complex.exp_add, modeEnergy]
  congr 1; push_cast; ring

/-- **THEOREM** (the flow turns each level at its own rate). The diagonal entry of `e^{−itH}` at a
configuration is the phase factor `n^{−it}` of its level (`PrimeOrbitStates.rotation t n`). -/
theorem phase_cut (t : ℝ) (c : Config S N) :
    phase (cutEnergy S N) (-(t : ℂ)) c c = PrimeOrbitStates.rotation t (level S N c) := by
  rw [phase, diagonal_apply_eq, PrimeOrbitStates.rotation, cutEnergy_eq_log_level]
  congr 1; push_cast; ring

/-- The weight of the empty configuration (every oscillator unoccupied, level `1`). -/
theorem prob_cut_ground (β : ℝ) :
    prob (cutEnergy S N) β (fun _ => 0) = (∏ p ∈ S, truncMode N β p)⁻¹ := by
  rw [prob, partition_cut, weight, cutEnergy]
  simp

/-! ### Removing the truncation, then the cut -/

/-- **THEOREM**. For `β > 0` the truncated single-mode partition function tends to the full one,
`modePartition β p = (1 − p^{−β})⁻¹`, as `N → ∞`. -/
theorem truncMode_tendsto {β : ℝ} (hβ : 0 < β) (p : Nat.Primes) :
    Tendsto (fun N => truncMode N β p) atTop (𝓝 (modePartition β p)) := by
  have h := (summable_modeBoltzmann hβ p).hasSum.tendsto_sum_nat
  exact h.comp (tendsto_add_atTop_nat 1)

/-- **THEOREM**. For `β > 0` and a fixed set of primes `S`, the cut's partition function tends to
`Π_{p ∈ S} (1 − p^{−β})⁻¹` as the truncation is removed. -/
theorem partition_cut_tendsto {β : ℝ} (hβ : 0 < β) :
    Tendsto (fun N => partition (cutEnergy S N) β) atTop (𝓝 (∏ p ∈ S, modePartition β p)) := by
  simp_rw [partition_cut]
  exact tendsto_finsetProd S fun p _ => truncMode_tendsto hβ p

theorem prod_mono_of_one_le' {f : Nat.Primes → ℝ} (hf : ∀ p, 1 ≤ f p)
    {s t : Finset Nat.Primes} (h : s ⊆ t) : ∏ p ∈ s, f p ≤ ∏ p ∈ t, f p := by
  classical
  rw [← Finset.prod_sdiff h]
  have h1 : 1 ≤ ∏ p ∈ t \ s, f p := by
    simpa using Finset.prod_le_prod₀ (s := t \ s) (fun _ _ => zero_le_one) fun p _ => hf p
  have h0 : 0 ≤ ∏ p ∈ s, f p := Finset.prod_nonneg fun p _ => by linarith [hf p]
  nlinarith

/-- The weight of the empty configuration in the untruncated cut `S`:
`(Π_{p ∈ S} (1 − p^{−β})⁻¹)⁻¹`, the `N → ∞` limit of `prob_cut_ground`. -/
def groundWeight (β : ℝ) : ℝ := (∏ p ∈ S, modePartition β p)⁻¹

/-- **THEOREM** (the second fold as a limit of cuts). For `β > 0`, the weight of the empty
configuration stays bounded below by a positive constant uniformly over all finite sets of primes
exactly when `β > 1`. On the cold side the bound is `1/ζ(β)`; for `0 < β ≤ 1` it can be made as
small as one likes by reading more primes (`CondensationAxis.partial_products_unbounded`).
READING (not proved here): with `CondensationAxis.gibbs_exists_iff`, on the hot side there is no
normalised law on the levels for the cuts' weights to converge to. -/
theorem groundWeight_bounded_iff {β : ℝ} (hβ : 0 < β) :
    (∃ m > 0, ∀ S : Finset Nat.Primes, m ≤ groundWeight S β) ↔ 1 < β := by
  constructor
  · rintro ⟨m, hm, hS⟩
    by_contra h1
    apply partial_products_unbounded hβ (not_lt.mp h1)
    refine ⟨m⁻¹, ?_⟩
    rintro _ ⟨S, rfl⟩
    have hpos : 0 < ∏ p ∈ S, modePartition β p :=
      Finset.prod_pos fun p _ => lt_trans one_pos (modePartition_gt_one hβ p)
    have := hS S
    rw [groundWeight] at this
    exact (le_inv_comm₀ hm hpos).mp this
  · intro h1
    have hZ : 0 < gasPartition β := lt_trans one_pos (gasPartition_gt_one h1)
    refine ⟨(gasPartition β)⁻¹, inv_pos.mpr hZ, fun S => ?_⟩
    have hpos : 0 < ∏ p ∈ S, modePartition β p :=
      Finset.prod_pos fun p _ => lt_trans one_pos (modePartition_gt_one hβ p)
    rw [groundWeight]
    refine inv_anti₀ hpos ?_
    exact ge_of_tendsto (gasPartition_hasProd h1) (Filter.eventually_atTop.mpr ⟨S, fun t ht =>
      prod_mono_of_one_le' (fun p => (modePartition_gt_one hβ p).le) ht⟩)

/-- A prime cut with at least one prime and occupation up to at least `1` distinguishes energies. -/
theorem cutEnergy_nonconst {S : Finset Nat.Primes} {N : ℕ} (hS : S.Nonempty) (hN : 1 ≤ N) :
    ∃ c d : Config S N, cutEnergy S N c ≠ cutEnergy S N d := by
  obtain ⟨p0, hp0⟩ := hS
  let d : Config S N := fun p => if p = ⟨p0, hp0⟩ then ⟨1, by omega⟩ else 0
  refine ⟨fun _ => 0, d, ?_⟩
  have h1 : cutEnergy S N (fun _ => 0) = 0 := by simp [cutEnergy]
  have h2 : cutEnergy S N d = modeEnergy p0 := by
    rw [cutEnergy, Finset.sum_eq_single ⟨p0, hp0⟩]
    · simp [d]
    · intro p _ hp; simp [d, hp]
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [h1, h2]
  exact (modeEnergy_pos p0).ne

/-- **THEOREM** (fold premise 2 and section T as one statement). For a prime cut (`S` nonempty,
occupations up to `N ≥ 1`) at `β ≠ 0`:
1. the record's own flow (the modular flow of its state, `recordFlow`) is the oscillators'
   reversible flow at parameter `β τ`;
2. the record's state is KMS in the oscillators' parameter at imaginary `iθ` exactly when `θ = β`:
   the fold's inverse temperature is the imaginary period of the record's own time;
3. letting the cut grow (`N → ∞`, then all primes), the cuts' weights stay bounded below exactly
   when the whole splits into independent prime oscillators (`CondensationAxis.splits_iff`): for
   `β > 0`, exactly when `β > 1`. -/
theorem fold_is_temperature {S : Finset Nat.Primes} {N : ℕ} (hS : S.Nonempty) (hN : 1 ≤ N)
    {β : ℝ} (hβ : β ≠ 0) :
    (∀ (τ : ℂ) (A : Matrix (Config S N) (Config S N) ℂ),
        recordFlow (gibbs (cutEnergy S N) β) τ A = oscFlow (cutEnergy S N) (β * τ) A) ∧
      (∀ θ : ℝ, (∀ A B : Matrix (Config S N) (Config S N) ℂ,
          ((gibbs (cutEnergy S N) β).mat * A *
            oscFlow (cutEnergy S N) ((θ : ℂ) * Complex.I) B).trace =
          ((gibbs (cutEnergy S N) β).mat * B * A).trace) ↔ θ = β) ∧
      (0 < β → ((∃ m > 0, ∀ S' : Finset Nat.Primes, m ≤ groundWeight S' β) ↔
        ((∀ p, Summable (occupation β p)) ∧ Multipliable (modePartition β)))) :=
  ⟨recordFlow_gibbs _ β, kms_period_iff _ hβ (cutEnergy_nonconst hS hN),
    fun h0 => (groundWeight_bounded_iff h0).trans (splits_iff β).symm⟩

end PrimeCut

/-! ## §2. Information is energy locked into a configuration: the first law of the record's flow -/

section Info

variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]

/-- The energy `⟨H⟩_σ = Re tr(σ H)` of a state of the cut. -/
def energy (E : ι → ℝ) (σ : DensityMatrix ι) : ℝ := ((σ.mat * ham E).trace).re

/-- **THEOREM**. The modular energy of any `σ` measured by `ρ_β`'s generator is
`⟨K_β⟩_σ = β ⟨H⟩_σ + ln Z(β)`. -/
theorem modEnergy_gibbs (E : ι → ℝ) (β : ℝ) (σ : DensityMatrix ι) :
    modEnergy (gibbs E β) σ = β * energy E σ + Real.log (partition E β) := by
  rw [modEnergy, modHam_gibbs, Matrix.mul_add, Matrix.mul_smul, Matrix.mul_smul, Matrix.mul_one,
    Matrix.trace_add, Matrix.trace_smul, Matrix.trace_smul, σ.trace_eq_one, smul_eq_mul,
    smul_eq_mul, Complex.add_re, Complex.re_ofReal_mul, Complex.re_ofReal_mul, Complex.one_re,
    mul_one, energy]

/-- **THEOREM** (the first law of the cut's own flow). For every state `σ` of the cut,
`S(σ) − S(ρ_β) = β (⟨H⟩_σ − ⟨H⟩_β) − D(σ ‖ ρ_β)`. -/
theorem first_law_gibbs (E : ι → ℝ) (β : ℝ) (σ : DensityMatrix ι) :
    vonNeumannEntropy σ - vonNeumannEntropy (gibbs E β) =
      β * (energy E σ - energy E (gibbs E β)) - quantumRelEnt σ (gibbs E β) := by
  rw [first_law, modEnergy_gibbs, modEnergy_gibbs]; ring

/-- The mean energy `Σ_c p_β(c) E(c)` of the cut at `β`. -/
def meanE (E : ι → ℝ) (β : ℝ) : ℝ := ∑ c, prob E β c * E c

theorem energy_gibbs (E : ι → ℝ) (β : ℝ) : energy E (gibbs E β) = meanE E β := by
  rw [energy, gibbs, ham, diagonal_mul_diagonal, trace_diagonal, meanE, Complex.re_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [← Complex.ofReal_mul, Complex.ofReal_re]

/-- **THEOREM**. `S(ρ_β) = β ⟨H⟩_β + ln Z(β)`. -/
theorem entropy_gibbs (E : ι → ℝ) (β : ℝ) :
    vonNeumannEntropy (gibbs E β) = β * meanE E β + Real.log (partition E β) := by
  rw [entropy_eq_modEnergy, modEnergy_gibbs, energy_gibbs]

/-- The **unfolded** state: `β = 0`, every configuration equally weighted. -/
abbrev unfolded (E : ι → ℝ) : DensityMatrix ι := gibbs E 0

/-- The **information** a state holds: its entropy deficit from the unfolded state,
`I(σ) = S(ρ₀) − S(σ)` (nats). -/
def info (E : ι → ℝ) (σ : DensityMatrix ι) : ℝ :=
  vonNeumannEntropy (unfolded E) - vonNeumannEntropy σ

/-- The **locked energy** of a state: the energy it holds below the unfolded state,
`L(σ) = ⟨H⟩₀ − ⟨H⟩_σ`. -/
def locked (E : ι → ℝ) (σ : DensityMatrix ι) : ℝ := energy E (unfolded E) - energy E σ

/-- **THEOREM** (information is a relative entropy). `I(σ) = D(σ ‖ ρ₀)` for every state of the cut:
the unfolded state's generator is a constant, so the first law has no energy term. -/
theorem info_eq_relEnt (E : ι → ℝ) (σ : DensityMatrix ι) :
    info E σ = quantumRelEnt σ (unfolded E) := by
  have h := first_law_gibbs E 0 σ
  rw [info]; linarith

/-- **THEOREM** (information is energy locked into a configuration, exactly). At every `β`,
`I(ρ_β) = β L(ρ_β) − D(ρ₀ ‖ ρ_β)`: the information of the folded state is `β` times the energy it
has locked, less the relative entropy of the unfolded state from the folded one. -/
theorem info_eq_locked (E : ι → ℝ) (β : ℝ) :
    info E (gibbs E β) = β * locked E (gibbs E β) - quantumRelEnt (unfolded E) (gibbs E β) := by
  have h := first_law_gibbs E β (unfolded E)
  rw [info, locked]; linarith

/-- **THEOREM** (the same in bits). `I(ρ_β)/ln 2 = β L(ρ_β)/ln 2 − D(ρ₀ ‖ ρ_β)/ln 2`. -/
theorem info_bits (E : ι → ℝ) (β : ℝ) :
    info E (gibbs E β) / Real.log 2 =
      β * locked E (gibbs E β) / Real.log 2 -
        quantumRelEnt (unfolded E) (gibbs E β) / Real.log 2 := by
  rw [info_eq_locked, sub_div]

/-- **THEOREM** (the budget). `I(ρ_β) ≤ β L(ρ_β)`. -/
theorem info_le_locked (E : ι → ℝ) (β : ℝ) :
    info E (gibbs E β) ≤ β * locked E (gibbs E β) := by
  rw [info_eq_locked]
  linarith [relEnt_nonneg (gibbs_faithful E β) (unfolded E)]

theorem prob_of_const (E : ι → ℝ) (hE : ∀ c d, E c = E d) (β : ℝ) (c : ι) :
    prob E β c = 1 / Fintype.card ι := by
  have hw : ∀ d, weight E β d = weight E β c := fun d => by rw [weight, weight, hE d c]
  rw [prob, partition]
  simp_rw [hw]
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have := weight_pos E β c
  have hc : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.mpr Fintype.card_pos
  field_simp

/-- **THEOREM** (without a fold, no difference). The cut's state at `β` is the unfolded state
exactly when `β = 0` or every configuration has the same energy. -/
theorem gibbs_eq_unfolded_iff (E : ι → ℝ) (β : ℝ) :
    gibbs E β = unfolded E ↔ β = 0 ∨ ∀ c d, E c = E d := by
  constructor
  · intro h
    by_contra hne
    push Not at hne
    obtain ⟨hβ, c, d, hcd⟩ := hne
    have hdiag : ∀ x, prob E β x = prob E 0 x := fun x => by
      have := congrArg (fun ρ : DensityMatrix ι => ρ.mat x x) h
      simp only [gibbs, diagonal_apply_eq] at this
      exact_mod_cast this
    have h0 : prob E 0 c = prob E 0 d := by
      rw [prob, prob, weight, weight]; simp
    exact prob_ne E hβ hcd (by rw [hdiag, hdiag, h0])
  · rintro (rfl | hE)
    · rfl
    · apply DensityMatrix.ext
      simp only [gibbs, prob_of_const E hE]

/-- **THEOREM** (a first fold is needed for any information). `I(ρ_β) = 0` exactly when `β = 0` or
the energy does not distinguish configurations. -/
theorem info_eq_zero_iff (E : ι → ℝ) (β : ℝ) :
    info E (gibbs E β) = 0 ↔ β = 0 ∨ ∀ c d, E c = E d := by
  rw [info_eq_relEnt, ← gibbs_eq_unfolded_iff,
    (quantumRelEnt_nonneg_and_eq_zero_iff (ker_of_faithful (gibbs_faithful E 0) _)).2]

/-! ### `dS = β dE` along the cut's states -/

/-- The variance of the energy at `β`: `⟨H²⟩_β − ⟨H⟩_β²`. -/
def varE (E : ι → ℝ) (β : ℝ) : ℝ := ∑ c, prob E β c * E c ^ 2 - meanE E β ^ 2

theorem varE_eq (E : ι → ℝ) (β : ℝ) : varE E β = ∑ c, prob E β c * (E c - meanE E β) ^ 2 := by
  have h1 := sum_prob E β
  have expand : ∀ c, prob E β c * (E c - meanE E β) ^ 2 =
      prob E β c * E c ^ 2 - 2 * meanE E β * (prob E β c * E c) +
        meanE E β ^ 2 * prob E β c := fun c => by ring
  simp_rw [expand]
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, h1,
    varE, meanE]
  ring

theorem varE_nonneg (E : ι → ℝ) (β : ℝ) : 0 ≤ varE E β := by
  rw [varE_eq]
  exact Finset.sum_nonneg fun c _ => mul_nonneg (prob_pos E β c).le (sq_nonneg _)

theorem hasDerivAt_weight (E : ι → ℝ) (β : ℝ) (c : ι) :
    HasDerivAt (fun b => weight E b c) (-(E c * weight E β c)) β := by
  have h := ((hasDerivAt_id β).neg.mul_const (E c)).exp
  convert h using 1
  · funext b; rfl
  · show -(E c * Real.exp (-β * E c)) = Real.exp (-β * E c) * (-1 * E c)
    ring

theorem hasDerivAt_partition (E : ι → ℝ) (β : ℝ) :
    HasDerivAt (fun b => partition E b) (-∑ c, E c * weight E β c) β := by
  have h := HasDerivAt.fun_sum (u := Finset.univ) fun c _ => hasDerivAt_weight E β c
  rw [← Finset.sum_neg_distrib]
  simpa [partition] using h

theorem meanE_eq (E : ι → ℝ) (b : ℝ) : meanE E b = (∑ c, E c * weight E b c) / partition E b := by
  rw [meanE, Finset.sum_div]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [prob]; ring

/-- **THEOREM**. `d⟨H⟩_β/dβ = −Var_β(H)`. -/
theorem hasDerivAt_meanE (E : ι → ℝ) (β : ℝ) :
    HasDerivAt (fun b => meanE E b) (-varE E β) β := by
  set A := ∑ c, E c ^ 2 * weight E β c
  set B := ∑ c, E c * weight E β c
  have hN : HasDerivAt (fun b => ∑ c, E c * weight E b c) (-A) β := by
    have := HasDerivAt.fun_sum (u := Finset.univ)
      fun c _ => (hasDerivAt_weight E β c).const_mul (E c)
    convert this using 1
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun c _ => ?_
    ring
  have hZ : HasDerivAt (fun b => partition E b) (-B) β := hasDerivAt_partition E β
  have hq := hN.div hZ (partition_pos E β).ne'
  have hfun : (fun b => meanE E b) = fun b => (∑ c, E c * weight E b c) / partition E b :=
    funext (meanE_eq E)
  rw [hfun]
  convert hq using 1
  have hZp := (partition_pos E β).ne'
  have hsq : ∑ c, prob E β c * E c ^ 2 = A / partition E β := by
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [prob]; ring
  rw [varE, meanE_eq, hsq]
  field_simp
  ring

/-- **THEOREM** (the thermodynamic identity on the cut, `dS = β dE`).
`dS(ρ_β)/dβ = β · d⟨H⟩_β/dβ = −β Var_β(H)`. -/
theorem hasDerivAt_entropy (E : ι → ℝ) (β : ℝ) :
    HasDerivAt (fun b => vonNeumannEntropy (gibbs E b)) (β * -varE E β) β := by
  have hlog : HasDerivAt (fun b => Real.log (partition E b)) (-meanE E β) β := by
    have := (hasDerivAt_partition E β).log (partition_pos E β).ne'
    convert this using 1
    rw [meanE_eq]; ring
  have h := ((hasDerivAt_id β).mul (hasDerivAt_meanE E β)).add hlog
  have hfun : (fun b => vonNeumannEntropy (gibbs E b)) =
      fun b => id b * meanE E b + Real.log (partition E b) := funext (entropy_gibbs E)
  rw [hfun]
  convert h using 1
  simp only [id_eq, one_mul]; ring

/-- **THEOREM** (information produced per unit energy locked is `β`). Along the cut's states,
`dL/dβ = Var_β(H) ≥ 0` and `dI/dβ = β · dL/dβ`. -/
theorem hasDerivAt_info_locked (E : ι → ℝ) (β : ℝ) :
    HasDerivAt (fun b => locked E (gibbs E b)) (varE E β) β ∧
      HasDerivAt (fun b => info E (gibbs E b)) (β * varE E β) β := by
  constructor
  · have h := (hasDerivAt_meanE E β).const_sub (meanE E 0)
    simp_rw [locked, energy_gibbs]
    simpa using h
  · have h := (hasDerivAt_entropy E β).const_sub (vonNeumannEntropy (unfolded E))
    simp_rw [info]
    convert h using 1; ring

end Info

/-! ## §3. Outside-blind, inside-defined: a fold's thermodynamics -/

section Inside

open Landauer

variable {ι M β : Type*} [Fintype ι] [DecidableEq ι] [Fintype M] [DecidableEq M] [Fintype β]
  [DecidableEq β]

/-- **THEOREM** (no instrument inside changes the outside's state). For any family of Kraus
operators `K_b` acting inside (on `ℂ^ι`), and any joint matrix `X` of inside and outside, entangled
or not: `tr_ι Σ_b (K_b ⊗ 1) X (K_b ⊗ 1)ᴴ = tr_ι X`. Unitaries, pinchings in any basis, and
registrations that pay their heat into a bath held inside (`ι = system × bath`) are cases.
COMPARISON: this is the no-signalling theorem of quantum mechanics. -/
theorem trSys_kraus (K : KrausFamily ι β) (X : Matrix (ι × M) (ι × M) ℂ) :
    trSys (∑ b, (K.op b ⊗ₖ (1 : Matrix M M ℂ)) * X * (K.op b ⊗ₖ (1 : Matrix M M ℂ))ᴴ) =
      trSys X := by
  rw [trSys_sum]
  simp_rw [conjTranspose_kronecker, conjTranspose_one, trSys_kron_conj]
  rw [← trSys_sum, ← Finset.sum_mul, ← kron_one_sum, K.complete, trSys_one_kron_mul]

/-- **THEOREM** (outside-blind, at every step). Along any inside history (unitaries and
registrations inside, `EntangledHistory`), every function of the outside's state takes the same
value at every step. -/
theorem outside_blind {α : Type*} (E : EntangledHistory ι M β) (f : DensityMatrix M → α)
    (k : ℕ) : f (memMarginal (E.joint.state k)) = f (memMarginal E.ω) := by
  rw [E.memMarginal_state]

/-- **THEOREM** (inside-defined: the entropy a fold produces is a function of the inside's own
state). For any inside history, the entropy the inside's state gains at step `k` is the relative
entropy `D(ρ'_k ‖ P_k ρ'_k)` of the inside's own state `ρ'_k` (after the step's unitary) from its
registered version. It is computed from the inside's history `E.sys` alone (built from the inside's
marginal, its unitaries and its blocks); the outside does not enter. -/
theorem inside_cost (E : EntangledHistory ι M β) (k : ℕ) :
    vonNeumannEntropy (sysMarginal (E.joint.state (k + 1))) -
        vonNeumannEntropy (sysMarginal (E.joint.state k)) =
      quantumRelEnt (E.sys.pre k) (pinchDensity (E.blk k) (E.sys.pre k)) := by
  have hpre : vonNeumannEntropy (E.sys.pre k) = vonNeumannEntropy (E.sys.state k) :=
    vonNeumann_unitaryConj (E.unitary k) (E.sys.state k)
  rw [E.sysMarginal_state, E.sysMarginal_state, QuantumHistory.state_succ, ← hpre]
  exact vonNeumann_pinch_sub_eq_relEnt _ _

/-- The mutual information `I(in : out) = S(in) + S(out) − S(whole)` at step `k`. -/
def mutualInfo (E : EntangledHistory ι M β) (k : ℕ) : ℝ :=
  vonNeumannEntropy (sysMarginal (E.joint.state k)) +
    vonNeumannEntropy (memMarginal (E.joint.state k)) - vonNeumannEntropy (E.joint.state k)

/-- **THEOREM** (what the outside can see: the change of correlation, exactly). At every step of an
inside history, `I_{k+1} − I_k = D(ρ'_in ‖ P ρ'_in) − D(ω'_k ‖ (P ⊗ 1) ω'_k)`: the inside's own
entropy production less the whole's. The outside's state does not change; only the correlation
does. -/
theorem mutualInfo_step (E : EntangledHistory ι M β) (k : ℕ) :
    mutualInfo E (k + 1) - mutualInfo E k =
      quantumRelEnt (E.sys.pre k) (pinchDensity (E.blk k) (E.sys.pre k)) -
        quantumRelEnt (E.joint.pre k) (pinchDensity (E.joint.blk k) (E.joint.pre k)) := by
  have hin := inside_cost E k
  have hj : vonNeumannEntropy (E.joint.state (k + 1)) - vonNeumannEntropy (E.joint.state k) =
      quantumRelEnt (E.joint.pre k) (pinchDensity (E.joint.blk k) (E.joint.pre k)) := by
    have hpre : vonNeumannEntropy (E.joint.pre k) = vonNeumannEntropy (E.joint.state k) :=
      vonNeumann_unitaryConj (E.joint.unitary k) (E.joint.state k)
    rw [QuantumHistory.state_succ, ← hpre]
    exact vonNeumann_pinch_sub_eq_relEnt _ _
  have hm : vonNeumannEntropy (memMarginal (E.joint.state (k + 1))) =
      vonNeumannEntropy (memMarginal (E.joint.state k)) := by
    rw [E.memMarginal_state, E.memMarginal_state]
  unfold mutualInfo
  linarith

/-- **THEOREM** (the Bell pair: the fold shows only in the correlation). For the Bell pair with the
inside pinched once in `{|0⟩, |1⟩}` (`bellHistory`), neither the inside's state nor the outside's
changes, and the mutual information falls by exactly `ln 2`: one bit. -/
theorem bell_fold_only_in_correlation :
    sysMarginal (bellHistory.joint.state 1) = sysMarginal (bellHistory.joint.state 0) ∧
      memMarginal (bellHistory.joint.state 1) = memMarginal (bellHistory.joint.state 0) ∧
      mutualInfo bellHistory 1 - mutualInfo bellHistory 0 = -Real.log 2 := by
  have hs : sysMarginal (bellHistory.joint.state 1) = sysMarginal (bellHistory.joint.state 0) := by
    rw [bellHistory.sysMarginal_state, bellHistory.sysMarginal_state, bell_sysState_one]
  have hm : memMarginal (bellHistory.joint.state 1) = memMarginal (bellHistory.joint.state 0) := by
    rw [bellHistory.memMarginal_state, bellHistory.memMarginal_state]
  refine ⟨hs, hm, ?_⟩
  unfold mutualInfo
  rw [hs, hm, bell_jointEntropy_one]
  have h0 : vonNeumannEntropy (bellHistory.joint.state 0) = 0 := bell_jointEntropy_zero
  rw [h0]; ring

/-! ### The witness: two wholes the outside cannot tell apart -/

/-- The product of an inside state and an outside state. -/
def kronDensity (ρ : DensityMatrix ι) (τ : DensityMatrix M) : DensityMatrix (ι × M) where
  mat := ρ.mat ⊗ₖ τ.mat
  posSemidef := ρ.posSemidef.kronecker τ.posSemidef
  trace_eq_one := by rw [trace_kronecker, ρ.trace_eq_one, τ.trace_eq_one, one_mul]

theorem memMarginal_kron (ρ : DensityMatrix ι) (τ : DensityMatrix M) :
    memMarginal (kronDensity ρ τ) = τ := by
  apply DensityMatrix.ext
  ext m m'
  change ∑ i, ρ.mat i i * τ.mat m m' = τ.mat m m'
  rw [← Finset.sum_mul]
  change ρ.mat.trace * _ = _
  rw [ρ.trace_eq_one, one_mul]

theorem sysMarginal_kron (ρ : DensityMatrix ι) (τ : DensityMatrix M) :
    sysMarginal (kronDensity ρ τ) = ρ := by
  apply DensityMatrix.ext
  ext i j
  change ∑ m, ρ.mat i j * τ.mat m m = ρ.mat i j
  rw [← Finset.mul_sum]
  change _ * τ.mat.trace = _
  rw [τ.trace_eq_one, mul_one]

/-- The inside's qubit in `|+⟩`. -/
def plusState : DensityMatrix Bool := sqrtState ProbDist.uniformBit

/-- The inside at the start: the qubit in `|+⟩`, its bath qubit in `|0⟩` (`false`). -/
def insideStart : DensityMatrix (Bool × Bool) := initialJointDensity plusState false

/-- **Whole 1.** The inside (qubit × bath) registers the qubit in `{|0⟩, |1⟩}` by copying it into
its own bath (`measurementUnitary`), at every step; the outside is in any state `τ`. -/
def registering (τ : DensityMatrix M) : EntangledHistory (Bool × Bool) M Unit where
  ω := kronDensity insideStart τ
  U _ := measurementUnitary id false
  unitary _ := (measurementUnitary_isUnitary id false).2
  blk _ _ := ()

/-- **Whole 2.** The same start; the inside does nothing. -/
def idle (τ : DensityMatrix M) : EntangledHistory (Bool × Bool) M Unit where
  ω := kronDensity insideStart τ
  U _ := 1
  unitary _ := by simp
  blk _ _ := ()

theorem pinch_unit {κ : Type*} [Fintype κ] [DecidableEq κ] (X : Matrix κ κ ℂ) :
    pinch (fun _ : κ => ()) X = X :=
  (pinch_eq_self_iff _ X).mpr fun _ _ h => absurd rfl h

theorem registering_inside_one (τ : DensityMatrix M) :
    (sysMarginal ((registering τ).joint.state 1)).mat =
      measurementDilation id false plusState.mat := by
  rw [(registering τ).sysMarginal_state]
  change pinch (fun _ => ()) (unitaryConj (measurementUnitary id false)
    (sysMarginal (kronDensity insideStart τ)).mat) = _
  rw [pinch_unit, sysMarginal_kron]
  rfl

theorem idle_inside (τ : DensityMatrix M) (k : ℕ) :
    sysMarginal ((idle τ).joint.state k) = insideStart := by
  rw [(idle τ).sysMarginal_state]
  induction k with
  | zero => exact sysMarginal_kron insideStart τ
  | succ k ih =>
    apply DensityMatrix.ext
    change pinch (fun _ => ()) (unitaryConj 1 ((idle τ).sys.state k).mat) = _
    rw [pinch_unit, ih]
    simp [unitaryConj]

theorem vonNeumann_plus : vonNeumannEntropy plusState = 0 := vonNeumann_sqrtState _

theorem diagDist_plus : diagDist plusState = ProbDist.uniformBit := diagDist_sqrtState _

/-- The inside's qubit (trace over its bath). -/
abbrev qubitOf (ρ : DensityMatrix (Bool × Bool)) : DensityMatrix Bool := sysMarginal ρ

/-- The inside's bath (trace over its qubit). -/
abbrev bathOf (ρ : DensityMatrix (Bool × Bool)) : DensityMatrix Bool := memMarginal ρ

theorem log_card_bool : Real.log (Fintype.card Bool : ℝ) = Real.log 2 := by simp

theorem bathOf_start : vonNeumannEntropy (bathOf insideStart) = 0 := by
  have hdiag : ∀ i j : Bool, i ≠ j → (bathOf insideStart).mat i j = 0 := by
    intro i j hij
    change ∑ a, (plusState.mat ⊗ₖ Matrix.single false false (1 : ℂ)) (a, i) (a, j) = 0
    refine Finset.sum_eq_zero fun a _ => ?_
    rw [kronecker_apply, Matrix.single_apply]
    by_cases hi : i = false <;> by_cases hj : j = false <;> simp_all
  rw [vonNeumann_of_diagonal _ hdiag]
  have : diagDist (bathOf insideStart) = ProbDist.pointMass false := by
    ext b
    change ((∑ a, (plusState.mat ⊗ₖ Matrix.single false false (1 : ℂ)) (a, b) (a, b))).re = _
    simp only [kronecker_apply, Matrix.single_apply, ProbDist.pointMass]
    rw [← Finset.sum_mul]
    change (plusState.mat.trace * _).re = _
    rw [plusState.trace_eq_one, one_mul]
    by_cases hb : b = false <;> simp [hb]
  rw [this, shannonEntropy_pointMass]

theorem qubitOf_start : vonNeumannEntropy (qubitOf insideStart) = 0 := by
  have : qubitOf insideStart = plusState := by
    apply DensityMatrix.ext
    ext i j
    change ∑ b, (plusState.mat ⊗ₖ Matrix.single false false (1 : ℂ)) (i, b) (j, b) = _
    simp [Matrix.single_apply]
  rw [this, vonNeumann_plus]

theorem registering_bath_one (τ : DensityMatrix M) :
    vonNeumannEntropy (bathOf (sysMarginal ((registering τ).joint.state 1))) = Real.log 2 := by
  have hmat : (bathOf (sysMarginal ((registering τ).joint.state 1))).mat =
      diagonal fun b : Bool => (blockProj id b * plusState.mat).trace := by
    change trSys (sysMarginal ((registering τ).joint.state 1)).mat = _
    rw [registering_inside_one, ← partialTraceLeft_measurementDilation]
    rfl
  have hdiag : ∀ i j : Bool, i ≠ j →
      (bathOf (sysMarginal ((registering τ).joint.state 1))).mat i j = 0 := by
    intro i j hij; rw [hmat]; simp [hij]
  rw [vonNeumann_of_diagonal _ hdiag]
  have : diagDist (bathOf (sysMarginal ((registering τ).joint.state 1))) = ProbDist.uniformBit := by
    rw [← diagDist_plus]
    ext b
    change ((bathOf (sysMarginal ((registering τ).joint.state 1))).mat b b).re =
      (plusState.mat b b).re
    rw [hmat, diagonal_apply_eq, trace_blockProj_mul]
    simp
  rw [this, ProbDist.uniformBit, shannonEntropy_uniform, log_card_bool]

theorem registering_qubit_one (τ : DensityMatrix M) :
    vonNeumannEntropy (qubitOf (sysMarginal ((registering τ).joint.state 1))) = Real.log 2 := by
  have hq : qubitOf (sysMarginal ((registering τ).joint.state 1)) =
      pinchDensity (fun i : Bool => i) plusState := by
    apply DensityMatrix.ext
    change trMem (sysMarginal ((registering τ).joint.state 1)).mat = _
    rw [registering_inside_one, pinchDensity_mat]
    exact partialTraceRight_measurementDilation id false plusState.mat
  rw [hq, vonNeumann_pinch_id, diagDist_plus, ProbDist.uniformBit, shannonEntropy_uniform,
    log_card_bool]

/-- **THEOREM** (the two wholes). For any outside state `τ`:
* at every step the outside's state is `τ` in both wholes;
* in whole 1 the inside's qubit gains `ln 2` of entropy (one bit registered) and the inside's bath
  gains `ln 2` of entropy at the first step (READING: for a bath at temperature `T`, Clausius'
  `δQ = T dS_bath` makes this the heat `k_B T ln 2`; the theorem proves the entropy);
* in whole 2 the inside's state never changes.
So no function of the outside's state, at any step, distinguishes a whole whose inside has paid
for a bit from one whose inside has done nothing. -/
theorem two_wholes (τ : DensityMatrix M) :
    (∀ k, memMarginal ((registering τ).joint.state k) = τ ∧
        memMarginal ((idle τ).joint.state k) = τ) ∧
      vonNeumannEntropy (qubitOf (sysMarginal ((registering τ).joint.state 1))) -
          vonNeumannEntropy (qubitOf (sysMarginal ((registering τ).joint.state 0))) =
        Real.log 2 ∧
      vonNeumannEntropy (bathOf (sysMarginal ((registering τ).joint.state 1))) -
          vonNeumannEntropy (bathOf (sysMarginal ((registering τ).joint.state 0))) =
        Real.log 2 ∧
      ∀ k, sysMarginal ((idle τ).joint.state k) = insideStart := by
  have h0 : sysMarginal ((registering τ).joint.state 0) = insideStart :=
    sysMarginal_kron insideStart τ
  refine ⟨fun k => ⟨?_, ?_⟩, ?_, ?_, idle_inside τ⟩
  · rw [(registering τ).memMarginal_state]; exact memMarginal_kron insideStart τ
  · rw [(idle τ).memMarginal_state]; exact memMarginal_kron insideStart τ
  · rw [registering_qubit_one, h0, qubitOf_start, sub_zero]
  · rw [registering_bath_one, h0, bathOf_start, sub_zero]

/-- **THEOREM** (no outside count of an inside fold). For every outside state `τ`, no function of
the outside's state changes by the bath entropy the inside's registration paid: the outside's count
of a fold made inside is zero. -/
theorem no_outside_count (τ : DensityMatrix M) :
    ¬ ∃ f : DensityMatrix M → ℝ,
      f (memMarginal ((registering τ).joint.state 1)) -
          f (memMarginal ((registering τ).joint.state 0)) =
        vonNeumannEntropy (bathOf (sysMarginal ((registering τ).joint.state 1))) -
          vonNeumannEntropy (bathOf (sysMarginal ((registering τ).joint.state 0))) := by
  rintro ⟨f, hf⟩
  rw [(two_wholes τ).2.2.1, (registering τ).memMarginal_state 1,
    (registering τ).memMarginal_state 0, sub_self] at hf
  exact (Real.log_pos one_lt_two).ne' hf.symm

end Inside

/-! ## §4. The horizon: where an inside quantity is counted outside -/

section Horizon

open Unification.RegistrationCore.HorizonPencil

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {ρ : DensityMatrix ι} {Mb : ModularIsBoost ρ}
  {J : Type*} {S : Finset J} {r τ₀ q : ℝ} {E s : J → ℝ}

/-- **THEOREM** (the horizon ledger in the record's own terms). Under the ledger's NAMED HYPOTHESIS
`ModularLedger.ticks_are_entropy` (the outside's lost ticks for emitter `i` are the bits the
horizon record's state gains from its crossing), the outside's count, in nats, is the record's own
modular energy gained less the relative entropy of the new state from the old:
`ln 2 · lost_i = (⟨K_ρ⟩_{σ_i} − ⟨K_ρ⟩_ρ) − D(σ_i ‖ ρ)`. The outside's count equals the inside's
saturated count only when the crossing leaves the record's state unchanged
(`ModularLedger.energyIsTickCost_iff_unchanged`). -/
theorem lost_eq_inside_first_law (L : ModularLedger Mb S r τ₀ q E s) {i : J} (hi : i ∈ S) :
    Real.log 2 * lostTicksAt r τ₀ q (s i) =
      (modEnergy ρ (L.after i) - modEnergy ρ ρ) - quantumRelEnt (L.after i) ρ := by
  have hl : Real.log 2 ≠ 0 := (Real.log_pos one_lt_two).ne'
  rw [L.ticks_are_entropy i hi, mul_div_cancel₀ _ hl, first_law]

end Horizon

end

end Unification.RegistrationCore.FoldThermo

#print axioms Unification.RegistrationCore.FoldThermo.weight_pos
#print axioms Unification.RegistrationCore.FoldThermo.partition_pos
#print axioms Unification.RegistrationCore.FoldThermo.prob_pos
#print axioms Unification.RegistrationCore.FoldThermo.sum_prob
#print axioms Unification.RegistrationCore.FoldThermo.gibbs_faithful
#print axioms Unification.RegistrationCore.FoldThermo.spec_gibbs
#print axioms Unification.RegistrationCore.FoldThermo.log_prob
#print axioms Unification.RegistrationCore.FoldThermo.modHam_gibbs
#print axioms Unification.RegistrationCore.FoldThermo.modPow_gibbs
#print axioms Unification.RegistrationCore.FoldThermo.oscFlow_apply
#print axioms Unification.RegistrationCore.FoldThermo.oscFlow_eq_exp
#print axioms Unification.RegistrationCore.FoldThermo.recordFlow_gibbs
#print axioms Unification.RegistrationCore.FoldThermo.kms_gibbs
#print axioms Unification.RegistrationCore.FoldThermo.ew_ne_of_diag_ne
#print axioms Unification.RegistrationCore.FoldThermo.prob_ne
#print axioms Unification.RegistrationCore.FoldThermo.kms_period_iff
#print axioms Unification.RegistrationCore.FoldThermo.fold_mul_flow
#print axioms Unification.RegistrationCore.FoldThermo.cpartition_ofReal
#print axioms Unification.RegistrationCore.FoldThermo.cpartition_eq
#print axioms Unification.RegistrationCore.FoldThermo.cutEnergy_eq_log_level
#print axioms Unification.RegistrationCore.FoldThermo.truncMode_pos
#print axioms Unification.RegistrationCore.FoldThermo.weight_cut
#print axioms Unification.RegistrationCore.FoldThermo.partition_cut
#print axioms Unification.RegistrationCore.FoldThermo.prob_cut
#print axioms Unification.RegistrationCore.FoldThermo.cpartition_cut
#print axioms Unification.RegistrationCore.FoldThermo.cweight_mode
#print axioms Unification.RegistrationCore.FoldThermo.phase_cut
#print axioms Unification.RegistrationCore.FoldThermo.prob_cut_ground
#print axioms Unification.RegistrationCore.FoldThermo.truncMode_tendsto
#print axioms Unification.RegistrationCore.FoldThermo.partition_cut_tendsto
#print axioms Unification.RegistrationCore.FoldThermo.prod_mono_of_one_le'
#print axioms Unification.RegistrationCore.FoldThermo.groundWeight_bounded_iff
#print axioms Unification.RegistrationCore.FoldThermo.cutEnergy_nonconst
#print axioms Unification.RegistrationCore.FoldThermo.fold_is_temperature
#print axioms Unification.RegistrationCore.FoldThermo.modEnergy_gibbs
#print axioms Unification.RegistrationCore.FoldThermo.first_law_gibbs
#print axioms Unification.RegistrationCore.FoldThermo.energy_gibbs
#print axioms Unification.RegistrationCore.FoldThermo.entropy_gibbs
#print axioms Unification.RegistrationCore.FoldThermo.info_eq_relEnt
#print axioms Unification.RegistrationCore.FoldThermo.info_eq_locked
#print axioms Unification.RegistrationCore.FoldThermo.info_bits
#print axioms Unification.RegistrationCore.FoldThermo.info_le_locked
#print axioms Unification.RegistrationCore.FoldThermo.prob_of_const
#print axioms Unification.RegistrationCore.FoldThermo.gibbs_eq_unfolded_iff
#print axioms Unification.RegistrationCore.FoldThermo.info_eq_zero_iff
#print axioms Unification.RegistrationCore.FoldThermo.varE_eq
#print axioms Unification.RegistrationCore.FoldThermo.varE_nonneg
#print axioms Unification.RegistrationCore.FoldThermo.hasDerivAt_weight
#print axioms Unification.RegistrationCore.FoldThermo.hasDerivAt_partition
#print axioms Unification.RegistrationCore.FoldThermo.meanE_eq
#print axioms Unification.RegistrationCore.FoldThermo.hasDerivAt_meanE
#print axioms Unification.RegistrationCore.FoldThermo.hasDerivAt_entropy
#print axioms Unification.RegistrationCore.FoldThermo.hasDerivAt_info_locked
#print axioms Unification.RegistrationCore.FoldThermo.trSys_kraus
#print axioms Unification.RegistrationCore.FoldThermo.outside_blind
#print axioms Unification.RegistrationCore.FoldThermo.inside_cost
#print axioms Unification.RegistrationCore.FoldThermo.mutualInfo_step
#print axioms Unification.RegistrationCore.FoldThermo.bell_fold_only_in_correlation
#print axioms Unification.RegistrationCore.FoldThermo.memMarginal_kron
#print axioms Unification.RegistrationCore.FoldThermo.sysMarginal_kron
#print axioms Unification.RegistrationCore.FoldThermo.pinch_unit
#print axioms Unification.RegistrationCore.FoldThermo.registering_inside_one
#print axioms Unification.RegistrationCore.FoldThermo.idle_inside
#print axioms Unification.RegistrationCore.FoldThermo.vonNeumann_plus
#print axioms Unification.RegistrationCore.FoldThermo.diagDist_plus
#print axioms Unification.RegistrationCore.FoldThermo.log_card_bool
#print axioms Unification.RegistrationCore.FoldThermo.bathOf_start
#print axioms Unification.RegistrationCore.FoldThermo.qubitOf_start
#print axioms Unification.RegistrationCore.FoldThermo.registering_bath_one
#print axioms Unification.RegistrationCore.FoldThermo.registering_qubit_one
#print axioms Unification.RegistrationCore.FoldThermo.two_wholes
#print axioms Unification.RegistrationCore.FoldThermo.no_outside_count
#print axioms Unification.RegistrationCore.FoldThermo.lost_eq_inside_first_law
