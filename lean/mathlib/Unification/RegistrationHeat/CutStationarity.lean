import Unification.RegistrationHeat.CutEquilibrium

/-!
# Stationarity from reversibility and locality

Section AD of `docs/REGISTRATION_HEAT.md`. Rung: finite cuts (density matrices on finite index
types), as in sections T and Z. The ontology's modes are infinite-dimensional; §7 shows where the
finite rung itself decides the answer.

**The question.** Section Z proved Einstein's equation with no registration at the horizon from the
link deficit, the ball's modular energy and `Equilibrium` (`δS_area + δS_matter = 0` in every rest
frame). Proposal tested here: the whole changes reversibly and exchange is local, so a reversible
change inside a ball cannot change the ball's entropy (`CutEntropy.cut_entropy_blind`); at a product
reference the mutual information of the ball's link and matter sectors is at its minimum; so
`δS_links + δS_matter = 0`.

**§1–§3 (THEOREMS).** The tangent of a reversible change `e^{iεh}` at `ρ` is `i[h, ρ]` (`tangent`).
It is traceless, and against anything commuting with `ρ` it has zero expectation; `ρ` commutes with
its modular Hamiltonian, so a reversible change of a state changes neither its entropy nor its
modular energy at first order (`tangent_entropy_hasDerivAt`, `tangent_boost_zero`). At a product
reference `ρ_L ⊗ ρ_M`, the marginals of the tangent `i[H, ρ_L ⊗ ρ_M]` of a reversible change of the
whole region are tangents `i[h_L, ρ_L]`, `i[h_M, ρ_M]` of the sectors alone
(`partialTraceRight_tangent`, `partialTraceLeft_tangent`), so the link sector's entropy and the
matter sector's entropy are each stationary (`reversible_inside_stationary`), and the matter
variations reachable this way are exactly the `i[h, ρ_M]` (`reachable_matter_iff`). Inside a pure
whole, changes inside and outside the region act on its state as `U ρ Uᴴ` (`reducedLeft_local`).

**§4 (THEOREMS, finite).** A reversible change of the region from a product to a product moves
entropy between the sectors exactly: `ΔS_links + ΔS_matter = 0` (`finite_equilibrium`, from
`entropy_kron`). If the link sector starts maximally mixed, `ΔS_links ≤ 0 ≤ ΔS_matter`
(`finite_sign`) and the matter's modular energy rises by at least its entropy gain
(`finite_modEnergy_rises`).

**§5 (THEOREMS).** A maximally mixed link sector (the held ends of maximally entangled cut links,
`maxEnt_end_scalar`) is stationary under every first-order variation, crossing or not
(`link_sector_stationary`); so in the state reading `Equilibrium` is `δS_matter = 0`
(`state_reading_equilibrium_iff`).

**§6 (the join to Z; OBSTRUCTION).** `ReversibleInside` (the class of variations: every matter
variation is first-order reversible inside the ball, `reversibleInside_iff_joint`). Under it
`δS_matter = δK = 0` (`deltaS_matter_zero`, `deltaK_zero`), `Equilibrium` is "no link gain"
(`equilibrium_iff_no_link_gain`), and with `BallModularEnergy` the stress is `X g_ab`
(`reversible_inside_forces_vacuum`); with the exact deficit too, `G_ab + λ g_ab = 0`
(`reversible_inside_einstein`). The proposal's stationarity is a theorem, and it is empty: the
variations it covers carry no matter.

**§7.** `sectors_balance`: `ΔS_links + ΔS_matter = ΔS_region + ΔI` for any change; `mutualInfo_kron`.
`finite_charge_forces_vacuum` (OBSTRUCTION at the finite rung): finite changes of a finite matter
sector have bounded charge (`charge_bound`), and the ball's modular energy in every rest frame then
forces `T_ab ∝ g_ab`.

**§8 (WITNESS).** Two qubits in the ball (a link end `a`, a matter mode `m`), the link's other end
outside. The swap `a ↔ m` lowers the link sector's entropy by one link's entanglement `ln 2` and
raises the matter's by `ln 2`, exactly, with the ball's entropy fixed (`witness_exact`). Half way
(`(1 + i SWAP)/√2`) the sectors are correlated and `S_links + S_matter` exceeds its start by
`3 ln 2 − (3/2) ln 3 > 0` (`witness_half_swap`). The swap's tangent moves neither sector
(`witness_first_order`).
-/

namespace Unification.RegistrationCore.CutStationarity

open MeasurementAsErasure Matrix Filter Topology
open Unification (Quantum.partialTraceRight_posSemidef Quantum.partialTraceLeft_posSemidef)
open Unification.RegistrationCore.ModularFlow
open Unification.RegistrationCore.EntropyFirstLaw
open Unification.RegistrationCore.CutEquilibrium
open scoped Kronecker

set_option linter.unusedSectionVars false

noncomputable section

/-! ## §1. The tangent of a reversible change -/

section Tangent

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The first-order change of a state `ρ` under the reversible change `e^{iεh}`: `i[h, ρ]`. -/
def tangent (h ρ : Matrix ι ι ℂ) : Matrix ι ι ℂ := Complex.I • (h * ρ - ρ * h)

/-- **THEOREM**. A commutator is traceless. -/
theorem trace_tangent (h ρ : Matrix ι ι ℂ) : (tangent h ρ).trace = 0 := by
  rw [tangent, Matrix.trace_smul, Matrix.trace_sub, Matrix.trace_mul_comm, sub_self, smul_zero]

/-- **THEOREM**. Against any `K` that commutes with `ρ`, the tangent `i[h, ρ]` has zero expectation:
`tr(i[h, ρ] K) = i tr(h [ρ, K]) = 0`. -/
theorem trace_tangent_mul_of_commute (h ρ K : Matrix ι ι ℂ) (hc : ρ * K = K * ρ) :
    (tangent h ρ * K).trace = 0 := by
  rw [tangent, Matrix.smul_mul, Matrix.trace_smul, Matrix.sub_mul, Matrix.trace_sub]
  have : (ρ * h * K).trace = (h * ρ * K).trace := by
    calc (ρ * h * K).trace = (ρ * (h * K)).trace := by rw [Matrix.mul_assoc]
      _ = (h * K * ρ).trace := Matrix.trace_mul_comm _ _
      _ = (h * ρ * K).trace := by rw [Matrix.mul_assoc, ← hc, ← Matrix.mul_assoc]
  rw [this, sub_self, smul_zero]

/-- **THEOREM**. A state commutes with its own modular Hamiltonian. -/
theorem modHam_commute (ρ : DensityMatrix ι) : ρ.mat * modHam ρ = modHam ρ * ρ.mat := by
  rw [modHam_eq_spec, mat_eq_spec ρ]
  exact spec_comm ρ _ _

/-- **THEOREM**. The modular energy of a state does not change at first order under any reversible
change of it: `Re tr(i[h, ρ] K_ρ) = 0`. -/
theorem tangent_modEnergy_zero (ρ : DensityMatrix ι) (h : Matrix ι ι ℂ) :
    (tangent h ρ.mat * modHam ρ).trace.re = 0 := by
  rw [trace_tangent_mul_of_commute h ρ.mat _ (modHam_commute ρ), Complex.zero_re]

/-- **THEOREM** (a reversible change is stationary). For a faithful `ρ` and any family equal to
`ρ + ε i[h, ρ]` near `ε = 0`, the entropy has derivative `0` at `0`. -/
theorem tangent_entropy_hasDerivAt {ρ : DensityMatrix ι} (hf : Faithful ρ) (h : Matrix ι ι ℂ)
    (fam : ℝ → DensityMatrix ι)
    (hfam : ∀ᶠ ε in 𝓝 (0 : ℝ), (fam ε).mat = ρ.mat + (ε : ℂ) • tangent h ρ.mat) :
    HasDerivAt (fun ε => vonNeumannEntropy (fam ε)) 0 0 := by
  have := entropy_hasDerivAt hf (tangent h ρ.mat) fam hfam
  rwa [tangent_modEnergy_zero] at this

/-- **THEOREM**. Under `ModularIsBoost ρ`, the boost charge does not change at first order under a
reversible change of `ρ`: `Re tr(i[h, ρ] B) = 0`. -/
theorem tangent_boost_zero {ρ : DensityMatrix ι} (M : ModularIsBoost ρ) (h : Matrix ι ι ℂ) :
    (tangent h ρ.mat * M.boost).trace.re = 0 := by
  have hK := tangent_modEnergy_zero ρ h
  rw [M.modHam_eq, Matrix.mul_add, Matrix.mul_smul, Matrix.mul_smul, Matrix.mul_one,
    Matrix.trace_add, Matrix.trace_smul, Matrix.trace_smul, trace_tangent, smul_zero, add_zero,
    smul_eq_mul, Complex.re_ofReal_mul] at hK
  have hc : (2 * Real.pi / M.ħ : ℝ) ≠ 0 := by
    have := M.ħ_pos; positivity
  exact (mul_eq_zero.mp hK).resolve_left hc

/-- **THEOREM**. Unitary conjugation does not change the von Neumann entropy. -/
theorem entropy_conj {ρ σ : DensityMatrix ι} {U : Matrix ι ι ℂ} (hU : Uᴴ * U = 1)
    (h : σ.mat = U * ρ.mat * Uᴴ) : vonNeumannEntropy σ = vonNeumannEntropy ρ :=
  CutEntropy.specEntropy_conj σ.isHermitian ρ.isHermitian hU h

/-- **THEOREM**. A state proportional to the identity has every eigenvalue equal to the constant. -/
theorem ew_of_scalar (ρ : DensityMatrix ι) (c : ℝ) (h : ρ.mat = (c : ℂ) • (1 : Matrix ι ι ℂ))
    (i : ι) : ew ρ i = c := by
  have hD : diagonal (fun i => ((ew ρ i : ℝ) : ℂ)) = star (eb ρ) * ρ.mat * eb ρ := by
    have e : ρ.mat = eb ρ * diagonal (fun i => ((ew ρ i : ℝ) : ℂ)) * star (eb ρ) := mat_eq_spec ρ
    rw [e]
    calc diagonal (fun i => ((ew ρ i : ℝ) : ℂ))
        = (star (eb ρ) * eb ρ) * diagonal (fun i => ((ew ρ i : ℝ) : ℂ)) *
            (star (eb ρ) * eb ρ) := by rw [eb_star_mul, Matrix.one_mul, Matrix.mul_one]
      _ = _ := by simp only [Matrix.mul_assoc]
  rw [h, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, eb_star_mul] at hD
  have := congrFun (congrFun hD i) i
  simp only [diagonal_apply_eq, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul,
    mul_one] at this
  exact_mod_cast this

/-- **THEOREM**. The modular Hamiltonian of a state proportional to the identity is a multiple of
the identity: `K = −(ln c) · 1`. -/
theorem modHam_of_scalar (ρ : DensityMatrix ι) (c : ℝ)
    (h : ρ.mat = (c : ℂ) • (1 : Matrix ι ι ℂ)) :
    modHam ρ = ((-Real.log c : ℝ) : ℂ) • (1 : Matrix ι ι ℂ) := by
  rw [modHam_eq_spec, ← spec_one ρ, spec_smul]
  refine spec_congr ρ fun i => ?_
  rw [ew_of_scalar ρ c h i]
  push_cast; ring

/-- **THEOREM** (a maximally mixed sector is stationary under every variation). If `ρ` is a
faithful multiple of the identity, then along any family equal to `ρ + ε δ` near `0` (reversible or
not, crossing a cut or not) the entropy has derivative `0` at `0`. -/
theorem scalar_entropy_hasDerivAt {ρ : DensityMatrix ι} (hf : Faithful ρ) (c : ℝ)
    (h : ρ.mat = (c : ℂ) • (1 : Matrix ι ι ℂ)) (δ : Matrix ι ι ℂ) (fam : ℝ → DensityMatrix ι)
    (hfam : ∀ᶠ ε in 𝓝 (0 : ℝ), (fam ε).mat = ρ.mat + (ε : ℂ) • δ) :
    HasDerivAt (fun ε => vonNeumannEntropy (fam ε)) 0 0 := by
  have hd := entropy_hasDerivAt hf δ fam hfam
  rwa [modHam_of_scalar ρ c h, Matrix.mul_smul, Matrix.mul_one, Matrix.trace_smul,
    trace_eq_zero_of_line δ fam hfam, smul_zero, Complex.zero_re] at hd

end Tangent

/-! ## §2. Two sectors of one region: the link sector and the matter sector -/

section Sectors

variable {A B : Type*} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]

/-- The marginal on the first factor (the link sector): trace out the second. -/
def margL (ρ : DensityMatrix (A × B)) : DensityMatrix A where
  mat := partialTraceRight ρ.mat
  posSemidef := Quantum.partialTraceRight_posSemidef ρ.posSemidef
  trace_eq_one := by
    rw [partialTraceRight_eq_quantum, Quantum.partialTraceRight_trace]; exact ρ.trace_eq_one

/-- The marginal on the second factor (the matter sector): trace out the first. -/
def margM (ρ : DensityMatrix (A × B)) : DensityMatrix B where
  mat := partialTraceLeft ρ.mat
  posSemidef := Quantum.partialTraceLeft_posSemidef ρ.posSemidef
  trace_eq_one := by
    rw [partialTraceLeft_eq_quantum, Quantum.partialTraceLeft_trace]; exact ρ.trace_eq_one

theorem partialTraceLeft_apply (X : Matrix (A × B) (A × B) ℂ) (j j' : B) :
    partialTraceLeft X j j' = ∑ i, X (i, j) (i, j') := rfl

theorem partialTraceRight_apply (X : Matrix (A × B) (A × B) ℂ) (i i' : A) :
    partialTraceRight X i i' = ∑ j, X (i, j) (i', j) := rfl

theorem partialTraceLeft_add_smul (X Y : Matrix (A × B) (A × B) ℂ) (c : ℂ) :
    partialTraceLeft (X + c • Y) = partialTraceLeft X + c • partialTraceLeft Y := by
  ext j j'
  simp only [partialTraceLeft_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
    Finset.sum_add_distrib, Finset.mul_sum]

theorem partialTraceRight_add_smul (X Y : Matrix (A × B) (A × B) ℂ) (c : ℂ) :
    partialTraceRight (X + c • Y) = partialTraceRight X + c • partialTraceRight Y := by
  ext i i'
  simp only [partialTraceRight_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
    Finset.sum_add_distrib, Finset.mul_sum]

/-- **THEOREM**. The marginals of a product: `tr_L(ρ_L ⊗ ρ_M) = (tr ρ_L) ρ_M`. -/
theorem partialTraceLeft_kron (X : Matrix A A ℂ) (Y : Matrix B B ℂ) :
    partialTraceLeft (X ⊗ₖ Y) = X.trace • Y := by
  ext j j'
  simp only [partialTraceLeft_apply, kronecker_apply, Matrix.smul_apply, smul_eq_mul,
    Matrix.trace, Matrix.diag, Finset.sum_mul]

theorem partialTraceRight_kron (X : Matrix A A ℂ) (Y : Matrix B B ℂ) :
    partialTraceRight (X ⊗ₖ Y) = Y.trace • X := by
  ext i i'
  simp only [partialTraceRight_apply, kronecker_apply, Matrix.smul_apply, smul_eq_mul,
    Matrix.trace, Matrix.diag, Finset.mul_sum, Finset.sum_mul]
  exact Finset.sum_congr rfl fun j _ => by ring

/-- The effective generator a joint generator `H` induces on the matter sector, at a link state
`ρ_L`: `h_M = tr_L((ρ_L ⊗ 1) H)`. -/
def effM (ρL : Matrix A A ℂ) (H : Matrix (A × B) (A × B) ℂ) : Matrix B B ℂ :=
  Matrix.of fun j l => ∑ i, ∑ k, ρL i k * H (k, j) (i, l)

/-- The effective generator on the link sector, at a matter state `ρ_M`:
`h_L = tr_M((1 ⊗ ρ_M) H)`. -/
def effL (ρM : Matrix B B ℂ) (H : Matrix (A × B) (A × B) ℂ) : Matrix A A ℂ :=
  Matrix.of fun i k => ∑ j, ∑ l, ρM j l * H (i, l) (k, j)

theorem partialTraceLeft_mul_kron (ρL : Matrix A A ℂ) (ρM : Matrix B B ℂ)
    (H : Matrix (A × B) (A × B) ℂ) :
    partialTraceLeft (H * (ρL ⊗ₖ ρM)) = effM ρL H * ρM := by
  ext j j'
  simp only [partialTraceLeft, Matrix.mul_apply, kronecker_apply, effM, Matrix.of_apply,
    Fintype.sum_prod_type, Finset.sum_mul]
  conv_lhs => enter [2, i]; rw [Finset.sum_comm]
  conv_lhs => rw [Finset.sum_comm]
  conv_lhs => enter [2, y]; rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
    Finset.sum_congr rfl fun _ _ => by ring

theorem partialTraceLeft_kron_mul (ρL : Matrix A A ℂ) (ρM : Matrix B B ℂ)
    (H : Matrix (A × B) (A × B) ℂ) :
    partialTraceLeft ((ρL ⊗ₖ ρM) * H) = ρM * effM ρL H := by
  ext j j'
  simp only [partialTraceLeft, Matrix.mul_apply, kronecker_apply, effM, Matrix.of_apply,
    Fintype.sum_prod_type, Finset.mul_sum]
  conv_lhs => enter [2, i]; rw [Finset.sum_comm]
  conv_lhs => rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
    Finset.sum_congr rfl fun _ _ => by ring

theorem partialTraceRight_mul_kron (ρL : Matrix A A ℂ) (ρM : Matrix B B ℂ)
    (H : Matrix (A × B) (A × B) ℂ) :
    partialTraceRight (H * (ρL ⊗ₖ ρM)) = effL ρM H * ρL := by
  ext i i'
  simp only [partialTraceRight, Matrix.mul_apply, kronecker_apply, effL, Matrix.of_apply,
    Fintype.sum_prod_type, Finset.sum_mul]
  conv_lhs => rw [Finset.sum_comm]
  conv_lhs => enter [2, x]; rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
    Finset.sum_congr rfl fun _ _ => by ring

theorem partialTraceRight_kron_mul (ρL : Matrix A A ℂ) (ρM : Matrix B B ℂ)
    (H : Matrix (A × B) (A × B) ℂ) :
    partialTraceRight ((ρL ⊗ₖ ρM) * H) = ρL * effL ρM H := by
  ext i i'
  simp only [partialTraceRight, Matrix.mul_apply, kronecker_apply, effL, Matrix.of_apply,
    Fintype.sum_prod_type, Finset.mul_sum]
  conv_lhs => rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
    Finset.sum_congr rfl fun _ _ => by ring

/-- **THEOREM** (what a reversible change of the region does to the matter sector, at first order).
At a product reference `ρ_L ⊗ ρ_M`, the matter marginal of the tangent `i[H, ρ_L ⊗ ρ_M]` of any
reversible change of the whole region is the tangent `i[h_M, ρ_M]` of a reversible change of the
matter sector alone, `h_M = tr_L((ρ_L ⊗ 1) H)`. -/
theorem partialTraceLeft_tangent (ρL : Matrix A A ℂ) (ρM : Matrix B B ℂ)
    (H : Matrix (A × B) (A × B) ℂ) :
    partialTraceLeft (tangent H (ρL ⊗ₖ ρM)) = tangent (effM ρL H) ρM := by
  have e : tangent H (ρL ⊗ₖ ρM) = H * (ρL ⊗ₖ ρM) + (-1 : ℂ) • ((ρL ⊗ₖ ρM) * H) +
      (Complex.I - 1) • (H * (ρL ⊗ₖ ρM) - (ρL ⊗ₖ ρM) * H) := by
    rw [tangent]; module
  ext j j'
  simp only [tangent, partialTraceLeft_apply, Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul,
    ← Finset.mul_sum, Finset.sum_sub_distrib]
  rw [← partialTraceLeft_apply (H * (ρL ⊗ₖ ρM)), ← partialTraceLeft_apply ((ρL ⊗ₖ ρM) * H),
    partialTraceLeft_mul_kron, partialTraceLeft_kron_mul]

/-- **THEOREM**. The same for the link sector: `tr_M i[H, ρ_L ⊗ ρ_M] = i[h_L, ρ_L]`. -/
theorem partialTraceRight_tangent (ρL : Matrix A A ℂ) (ρM : Matrix B B ℂ)
    (H : Matrix (A × B) (A × B) ℂ) :
    partialTraceRight (tangent H (ρL ⊗ₖ ρM)) = tangent (effL ρM H) ρL := by
  ext i i'
  simp only [tangent, partialTraceRight_apply, Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul,
    ← Finset.mul_sum, Finset.sum_sub_distrib]
  rw [← partialTraceRight_apply (H * (ρL ⊗ₖ ρM)), ← partialTraceRight_apply ((ρL ⊗ₖ ρM) * H),
    partialTraceRight_mul_kron, partialTraceRight_kron_mul]

/-- **THEOREM** (step 1: reversible changes inside a region at a product reference). Let the region's
joint state on (link sector) ⊗ (matter sector) be the product `ρ_L ⊗ ρ_M` of faithful states, and
vary it along the tangent `i[H, ρ_L ⊗ ρ_M]` of any reversible change `e^{iεH}` of the region. Then
the link sector's entropy and the matter sector's entropy each have derivative `0`, and so has their
sum. -/
theorem reversible_inside_stationary {ρL : DensityMatrix A} {ρM : DensityMatrix B}
    (hL : Faithful ρL) (hM : Faithful ρM) (H : Matrix (A × B) (A × B) ℂ)
    (fam : ℝ → DensityMatrix (A × B))
    (hfam : ∀ᶠ ε in 𝓝 (0 : ℝ),
      (fam ε).mat = ρL.mat ⊗ₖ ρM.mat + (ε : ℂ) • tangent H (ρL.mat ⊗ₖ ρM.mat)) :
    HasDerivAt (fun ε => vonNeumannEntropy (margL (fam ε))) 0 0 ∧
      HasDerivAt (fun ε => vonNeumannEntropy (margM (fam ε))) 0 0 ∧
      HasDerivAt (fun ε => vonNeumannEntropy (margL (fam ε)) +
        vonNeumannEntropy (margM (fam ε))) 0 0 := by
  have h1 : HasDerivAt (fun ε => vonNeumannEntropy (margL (fam ε))) 0 0 := by
    refine tangent_entropy_hasDerivAt hL (effL ρM.mat H) (fun ε => margL (fam ε)) ?_
    filter_upwards [hfam] with ε hε
    simp only [margL]
    rw [hε, partialTraceRight_add_smul, partialTraceRight_kron, partialTraceRight_tangent,
      ρM.trace_eq_one, one_smul]
  have h2 : HasDerivAt (fun ε => vonNeumannEntropy (margM (fam ε))) 0 0 := by
    refine tangent_entropy_hasDerivAt hM (effM ρL.mat H) (fun ε => margM (fam ε)) ?_
    filter_upwards [hfam] with ε hε
    simp only [margM]
    rw [hε, partialTraceLeft_add_smul, partialTraceLeft_kron, partialTraceLeft_tangent,
      ρL.trace_eq_one, one_smul]
  refine ⟨h1, h2, ?_⟩
  have := h1.add h2
  rw [add_zero] at this
  exact this

/-- **THEOREM** (step 3: which matter variations a reversible change of the region reaches, at first
order). At a product reference, the matter marginals of the tangents `i[H, ρ_L ⊗ ρ_M]` of reversible
changes of the region are exactly the tangents `i[h, ρ_M]` of reversible changes of the matter
sector alone. `H` and `h` range over all matrices; the reversible changes are the Hermitian ones,
and the witness `H = 1 ⊗ h` is Hermitian when `h` is. -/
theorem reachable_matter_iff (ρL : DensityMatrix A) (ρM : Matrix B B ℂ) (δ : Matrix B B ℂ) :
    (∃ H : Matrix (A × B) (A × B) ℂ, partialTraceLeft (tangent H (ρL.mat ⊗ₖ ρM)) = δ) ↔
      ∃ h : Matrix B B ℂ, δ = tangent h ρM := by
  constructor
  · rintro ⟨H, rfl⟩
    exact ⟨effM ρL.mat H, partialTraceLeft_tangent _ _ _⟩
  · rintro ⟨h, rfl⟩
    refine ⟨(1 : Matrix A A ℂ) ⊗ₖ h, ?_⟩
    rw [partialTraceLeft_tangent]
    congr 1
    ext j l
    have htr : ∑ i, ρL.mat i i = 1 := ρL.trace_eq_one
    simp only [effM, Matrix.of_apply, kronecker_apply, Matrix.one_apply, ite_mul, one_mul,
      zero_mul, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    rw [← Finset.sum_mul, htr, one_mul]

end Sectors

/-! ## §3. The region as one side of a cut of a pure whole -/

section Region

open Unification.EntanglementSharedStructure (IsPureState IsUnitary reducedLeft reducedLeft_mat
  localUnitary_isPureState)

variable {Y Z : Type*} [Fintype Y] [DecidableEq Y] [Fintype Z] [DecidableEq Z]

/-- **THEOREM**. For a pure whole with coefficient matrix `C` across a cut, a reversible change `U`
inside the region and `W` outside it act on the region's state as `ρ ↦ U ρ Uᴴ`: the outside change
does nothing to it. -/
theorem reducedLeft_local {C : Matrix Y Z ℂ} (hC : IsPureState C) {U : Matrix Y Y ℂ}
    {W : Matrix Z Z ℂ} (hU : IsUnitary U) (hW : IsUnitary W) :
    (reducedLeft (U * C * Wᵀ) (localUnitary_isPureState hU hW hC)).mat =
      U * (reducedLeft C hC).mat * Uᴴ := by
  rw [reducedLeft_mat, reducedLeft_mat]
  have hWt : Wᵀ * (Wᵀ)ᴴ = 1 := by
    have h := congrArg Matrix.transpose hW.2
    rw [Matrix.transpose_mul, Matrix.transpose_one] at h
    have hct : (Wᴴ)ᵀ = (Wᵀ)ᴴ := by ext i j; simp
    rwa [hct] at h
  rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul]
  calc U * C * Wᵀ * ((Wᵀ)ᴴ * (Cᴴ * Uᴴ)) = U * C * (Wᵀ * (Wᵀ)ᴴ) * (Cᴴ * Uᴴ) := by
        simp only [Matrix.mul_assoc]
    _ = U * (C * Cᴴ) * Uᴴ := by rw [hWt, Matrix.mul_one]; simp only [Matrix.mul_assoc]

/-- **THEOREM** (the region's entropy, inside a pure whole). Reversible changes inside the region
and outside it leave the region's entropy unchanged, exactly. (`CutEntropy.entropy_blind`.) -/
theorem region_entropy_blind {C : Matrix Y Z ℂ} (hC : IsPureState C) {U : Matrix Y Y ℂ}
    {W : Matrix Z Z ℂ} (hU : IsUnitary U) (hW : IsUnitary W) :
    vonNeumannEntropy (reducedLeft (U * C * Wᵀ) (localUnitary_isPureState hU hW hC)) =
      vonNeumannEntropy (reducedLeft C hC) :=
  entropy_conj hU.2 (reducedLeft_local hC hU hW)

end Region

/-! ## §4. Finite changes: product to product -/

section Finite

variable {A B : Type*} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]

/-- The product state `ρ_L ⊗ ρ_M`. -/
def kronDensity (ρL : DensityMatrix A) (ρM : DensityMatrix B) : DensityMatrix (A × B) where
  mat := ρL.mat ⊗ₖ ρM.mat
  posSemidef := ρL.posSemidef.kronecker ρM.posSemidef
  trace_eq_one := by rw [Matrix.trace_kronecker, ρL.trace_eq_one, ρM.trace_eq_one, mul_one]

/-- **THEOREM** (additivity; formalisation of the standard fact). `S(ρ_L ⊗ ρ_M) = S(ρ_L) + S(ρ_M)`. -/
theorem entropy_kron (ρL : DensityMatrix A) (ρM : DensityMatrix B) :
    vonNeumannEntropy (kronDensity ρL ρM) = vonNeumannEntropy ρL + vonNeumannEntropy ρM := by
  set U := eb ρL ⊗ₖ eb ρM
  have hU : Uᴴ * U = 1 := by
    rw [conjTranspose_kronecker, ← mul_kronecker_mul, ← Matrix.star_eq_conjTranspose,
      ← Matrix.star_eq_conjTranspose, eb_star_mul, eb_star_mul, one_kronecker_one]
  set p : A × B → ℝ := fun x => ew ρL x.1 * ew ρM x.2
  have hD : (diagonal (fun x => ((p x : ℝ) : ℂ))).IsHermitian := by
    rw [isHermitian_diagonal_iff]; intro x; exact Complex.conj_ofReal _
  have hmat : (kronDensity ρL ρM).mat = U * diagonal (fun x => ((p x : ℝ) : ℂ)) * Uᴴ := by
    have e1 : ρL.mat = eb ρL * diagonal (fun i => ((ew ρL i : ℝ) : ℂ)) * star (eb ρL) :=
      mat_eq_spec ρL
    have e2 : ρM.mat = eb ρM * diagonal (fun i => ((ew ρM i : ℝ) : ℂ)) * star (eb ρM) :=
      mat_eq_spec ρM
    have hdk : diagonal (fun x => ((p x : ℝ) : ℂ)) =
        diagonal (fun i => ((ew ρL i : ℝ) : ℂ)) ⊗ₖ diagonal (fun i => ((ew ρM i : ℝ) : ℂ)) := by
      rw [diagonal_kronecker_diagonal]; congr 1; funext x; simp [p]
    show ρL.mat ⊗ₖ ρM.mat = _
    rw [e1, e2, hdk, conjTranspose_kronecker, ← Matrix.star_eq_conjTranspose,
      ← Matrix.star_eq_conjTranspose, ← mul_kronecker_mul, ← mul_kronecker_mul]
  rw [vonNeumannEntropy_eq_specEntropy,
    CutEntropy.specEntropy_conj _ hD hU hmat, specEntropy_diagonal p hD]
  simp only [p, Fintype.sum_prod_type, Real.negMulLog_mul, Finset.sum_add_distrib,
    ← Finset.mul_sum, ← Finset.sum_mul, ρL.sum_eigenvalues_eq_one, ρM.sum_eigenvalues_eq_one,
    one_mul]
  rfl

/-- **THEOREM** (the lead's statement, exact form). Let a reversible change `U` of a region take a
product state `ρ_L ⊗ ρ_M` of its link and matter sectors to a product state `σ_L ⊗ σ_M`. Then the
entropy the link sector loses is exactly the entropy the matter sector gains:
`ΔS_L + ΔS_M = 0`. -/
theorem finite_equilibrium (ρL σL : DensityMatrix A) (ρM σM : DensityMatrix B)
    {U : Matrix (A × B) (A × B) ℂ} (hU : Uᴴ * U = 1)
    (h : σL.mat ⊗ₖ σM.mat = U * (ρL.mat ⊗ₖ ρM.mat) * Uᴴ) :
    (vonNeumannEntropy σL - vonNeumannEntropy ρL) +
      (vonNeumannEntropy σM - vonNeumannEntropy ρM) = 0 := by
  have := entropy_conj (ρ := kronDensity ρL ρM) (σ := kronDensity σL σM) hU h
  rw [entropy_kron, entropy_kron] at this
  linarith

/-- **THEOREM**. A state `c · 1` on a nonempty index has entropy `ln |A|`. -/
theorem entropy_of_scalar [Nonempty A] (ρ : DensityMatrix A) (c : ℝ)
    (h : ρ.mat = (c : ℂ) • (1 : Matrix A A ℂ)) :
    vonNeumannEntropy ρ = Real.log (Fintype.card A) := by
  have hew := ew_of_scalar ρ c h
  have hc : (Fintype.card A : ℝ) * c = 1 := by
    have := ρ.sum_eigenvalues_eq_one
    simp only [ew] at hew
    rw [Finset.sum_congr rfl fun i _ => hew i, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul] at this
    exact this
  have hn : (0 : ℝ) < Fintype.card A := Nat.cast_pos.mpr Fintype.card_pos
  have hc' : c = (Fintype.card A : ℝ)⁻¹ := by field_simp; linarith
  unfold vonNeumannEntropy
  simp only [ew] at hew
  rw [Finset.sum_congr rfl fun i _ => by rw [hew i], Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul, hc', Real.negMulLog, Real.log_inv]
  field_simp

/-- **THEOREM** (the sign). If the link sector starts maximally mixed (`ρ_L = c · 1`, as for the held
ends of maximally entangled cut links), a reversible change of the region from product to product
can only move entropy out of the link sector into the matter sector: `ΔS_L ≤ 0 ≤ ΔS_M`. -/
theorem finite_sign [Nonempty A] (ρL σL : DensityMatrix A) (ρM σM : DensityMatrix B) (c : ℝ)
    (hL : ρL.mat = (c : ℂ) • (1 : Matrix A A ℂ))
    {U : Matrix (A × B) (A × B) ℂ} (hU : Uᴴ * U = 1)
    (h : σL.mat ⊗ₖ σM.mat = U * (ρL.mat ⊗ₖ ρM.mat) * Uᴴ) :
    vonNeumannEntropy σL - vonNeumannEntropy ρL ≤ 0 ∧
      0 ≤ vonNeumannEntropy σM - vonNeumannEntropy ρM := by
  have h0 := finite_equilibrium ρL σL ρM σM hU h
  have hmax : vonNeumannEntropy σL ≤ Real.log (Fintype.card A) := by
    refine (EntanglementSharedStructure.vonNeumannEntropy_le_log_rank_and_eq_iff σL).1.trans ?_
    rcases Nat.eq_zero_or_pos σL.mat.rank with hr | hr
    · rw [hr, Nat.cast_zero, Real.log_zero]
      exact Real.log_nonneg (by exact_mod_cast Fintype.card_pos)
    · exact Real.log_le_log (by exact_mod_cast hr) (by exact_mod_cast σL.mat.rank_le_card_width)
  rw [entropy_of_scalar ρL c hL] at h0 ⊢
  constructor <;> linarith

/-- **THEOREM** (the matter's modular energy can only rise). In the same situation, with `ρ_M`
faithful, the matter's modular energy, measured by its own generator, rises by at least the entropy
it gains: `Δ⟨K_M⟩ ≥ ΔS_M ≥ 0`. -/
theorem finite_modEnergy_rises [Nonempty A] (ρL σL : DensityMatrix A) (ρM σM : DensityMatrix B)
    (hM : Faithful ρM) (c : ℝ) (hL : ρL.mat = (c : ℂ) • (1 : Matrix A A ℂ))
    {U : Matrix (A × B) (A × B) ℂ} (hU : Uᴴ * U = 1)
    (h : σL.mat ⊗ₖ σM.mat = U * (ρL.mat ⊗ₖ ρM.mat) * Uᴴ) :
    0 ≤ vonNeumannEntropy σM - vonNeumannEntropy ρM ∧
      vonNeumannEntropy σM - vonNeumannEntropy ρM ≤ modEnergy ρM σM - modEnergy ρM ρM :=
  ⟨(finite_sign ρL σL ρM σM c hL hU h).2, entropy_gain_le hM σM⟩

end Finite

/-! ## §5. The maximally mixed link sector -/

section LinkSector

variable {A B : Type*} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]

/-- **THEOREM** (state reading: the link sector is stationary under every variation). If the link
sector of a region's product reference `ρ_L ⊗ ρ_M` is a faithful multiple of the identity (the held
ends of maximally entangled cut links), then along every family `ρ_L ⊗ ρ_M + ε δ` (reversible or
not, crossing the cut or not) the link sector's entropy has derivative `0`. -/
theorem link_sector_stationary {ρL : DensityMatrix A} {ρM : DensityMatrix B} (hL : Faithful ρL)
    (c : ℝ) (hc : ρL.mat = (c : ℂ) • (1 : Matrix A A ℂ)) (δ : Matrix (A × B) (A × B) ℂ)
    (fam : ℝ → DensityMatrix (A × B))
    (hfam : ∀ᶠ ε in 𝓝 (0 : ℝ), (fam ε).mat = ρL.mat ⊗ₖ ρM.mat + (ε : ℂ) • δ) :
    HasDerivAt (fun ε => vonNeumannEntropy (margL (fam ε))) 0 0 := by
  refine scalar_entropy_hasDerivAt hL c hc (partialTraceRight δ) (fun ε => margL (fam ε)) ?_
  filter_upwards [hfam] with ε hε
  simp only [margL]
  rw [hε, partialTraceRight_add_smul, partialTraceRight_kron, ρM.trace_eq_one, one_smul]

/-- **THEOREM** (state reading of `Equilibrium`). With a maximally mixed link sector, the first-order
change of `S_links + S_matter` along any family is the first-order change of `S_matter` alone: in the
state reading, `Equilibrium` says exactly that the matter's entropy is stationary. -/
theorem state_reading_equilibrium_iff {ρL : DensityMatrix A} {ρM : DensityMatrix B}
    (hL : Faithful ρL) (c : ℝ) (hc : ρL.mat = (c : ℂ) • (1 : Matrix A A ℂ))
    (δ : Matrix (A × B) (A × B) ℂ) (fam : ℝ → DensityMatrix (A × B))
    (hfam : ∀ᶠ ε in 𝓝 (0 : ℝ), (fam ε).mat = ρL.mat ⊗ₖ ρM.mat + (ε : ℂ) • δ) {dM : ℝ}
    (hM : HasDerivAt (fun ε => vonNeumannEntropy (margM (fam ε))) dM 0) :
    HasDerivAt (fun ε => vonNeumannEntropy (margL (fam ε)) +
      vonNeumannEntropy (margM (fam ε))) dM 0 := by
  have := (link_sector_stationary hL c hc δ fam hfam).add hM
  rwa [zero_add] at this

/-- **THEOREM**. The held end of a maximally entangled link is in the state `(1/|S|) · 1`. -/
theorem maxEnt_end_scalar {S : Type*} [Fintype S] [DecidableEq S] :
    CutEntropy.maxEntLink S * (CutEntropy.maxEntLink S)ᴴ =
      (((1 / (Fintype.card S : ℝ) : ℝ) : ℂ)) • (1 : Matrix S S ℂ) := by
  rw [CutEntropy.maxEntLink_mul, Matrix.smul_one_eq_diagonal]

end LinkSector

/-! ## §6. The join to section Z: the exchange ball -/

section Ball

open Unification.EntanglementEquilibrium
open Unification.Jacobson (minkowskiMatrix basisVec basisVec_dotProduct_mulVec)

variable {d : ℕ} {V L S ι : Type*} [DecidableEq V] [Fintype L] [DecidableEq L] [Fintype S]
  [DecidableEq S] [Fintype ι] [DecidableEq ι] (B : ExchangeBall d V L S ι)

/-- **CLASS OF VARIATIONS** (`ReversibleInside`). In every rest frame the ball's matter variation is,
to first order, a reversible change of the ball: `δ_u = i[h_u, ρ]` (`h_u` any matrix; the
reversible changes are the Hermitian `h_u`, and every conclusion below holds for all `h_u`). By `reachable_matter_iff` these
are exactly the matter marginals of the tangents `i[H, ρ_L ⊗ ρ]` of reversible changes `e^{iεH}` of
the whole ball (link sector and matter sector together) at a product reference
(`reversibleInside_iff_joint`). -/
def ReversibleInside : Prop := ∀ u, IsRestFrame u → ∃ h : Matrix ι ι ℂ, B.δ u = tangent h B.ρ.mat

/-- **THEOREM**. `ReversibleInside` is the same as: every matter variation is the matter marginal of
the tangent of a reversible change of the ball's joint state, at any product reference. -/
theorem reversibleInside_iff_joint {A : Type*} [Fintype A] [DecidableEq A] (ρL : DensityMatrix A) :
    ReversibleInside B ↔ ∀ u, IsRestFrame u →
      ∃ H : Matrix (A × ι) (A × ι) ℂ, partialTraceLeft (tangent H (ρL.mat ⊗ₖ B.ρ.mat)) = B.δ u := by
  unfold ReversibleInside
  refine forall_congr' fun u => imp_congr_right fun _ => ?_
  rw [reachable_matter_iff]

/-- **THEOREM**. Under `ReversibleInside` the matter entropy does not change at first order. -/
theorem deltaS_matter_zero (hR : ReversibleInside B) {u : Fin d → ℝ} (hu : IsRestFrame u) :
    B.deltaS_matter u = 0 := by
  obtain ⟨h, hh⟩ := hR u hu
  unfold ExchangeBall.deltaS_matter
  refine (tangent_entropy_hasDerivAt B.faithful h (B.fam u) ?_).deriv
  have := B.line u
  rwa [hh] at this

/-- **THEOREM**. Under `ReversibleInside` the boost charge does not change at first order. -/
theorem deltaK_zero (hR : ReversibleInside B) {u : Fin d → ℝ} (hu : IsRestFrame u) :
    B.deltaK u = 0 := by
  obtain ⟨h, hh⟩ := hR u hu
  rw [ExchangeBall.deltaK, hh]
  exact tangent_boost_zero B.modular h

/-- **THEOREM**. Under `ReversibleInside`, `Equilibrium` holds exactly when no rest frame changes the
number of links the ball's boundary cuts. -/
theorem equilibrium_iff_no_link_gain (hR : ReversibleInside B) :
    B.Equilibrium ↔ ∀ u, IsRestFrame u → B.linkGain u = 0 := by
  unfold ExchangeBall.Equilibrium
  refine forall_congr' fun u => imp_congr_right fun hu => ?_
  rw [deltaS_matter_zero B hR hu, add_zero, B.deltaS_area_links]
  constructor
  · intro h
    have := (mul_eq_zero.mp h).resolve_left B.E_pos.ne'
    exact_mod_cast this
  · intro h; rw [h]; simp

/-- **THEOREM** (obstruction: reversible changes inside the ball carry only vacuum energy). Under
`ReversibleInside` and `BallModularEnergy`, `T_ab u^a u^b = −X` in every rest frame, so the stress is
`X g_ab`: a pure vacuum term. -/
theorem reversible_inside_forces_vacuum (hd : 2 ≤ d) (hR : ReversibleInside B)
    (hK : B.BallModularEnergy) : B.stress = B.X • minkowskiMatrix d := by
  have hcoef := areaDeficitCoefficient_pos hd B.ℓ_pos
  have hq : ∀ u, IsRestFrame u → u ⬝ᵥ (B.stress *ᵥ u) = -B.X := by
    intro u hu
    have h := hK u hu
    rw [deltaK_zero B hR hu] at h
    have := (mul_eq_zero.mp h.symm).resolve_left hcoef.ne'
    linarith
  have hM := symm_eq_smul_of_restFrame_bounded hd B.stress B.stress_symm |B.X|
    fun u hu => by rw [hq u hu, abs_neg]
  have h00 : B.stress (z0 hd) (z0 hd) = -B.X := by
    have := hq _ (isRestFrame_time hd)
    rwa [basisVec_dotProduct_mulVec] at this
  rw [hM, h00, neg_neg]

/-- **THEOREM** (what Einstein's equation says on reversible changes inside the ball). Under
`ReversibleInside`, `ExactLinkDeficit`, `BallModularEnergy` and `Equilibrium`: `G_ab + λ g_ab = 0`
and `T_ab = X g_ab`. The equation holds, with vacuum on both sides. -/
theorem reversible_inside_einstein (hd : 2 ≤ d) (hR : ReversibleInside B)
    (hD : B.ExactLinkDeficit) (hK : B.BallModularEnergy) (hEq : B.Equilibrium) :
    B.einstein + B.referenceCurvature • minkowskiMatrix d = 0 ∧
      B.stress = B.X • minkowskiMatrix d := by
  refine ⟨?_, reversible_inside_forces_vacuum B hd hR hK⟩
  have hcoef := areaDeficitCoefficient_pos hd B.ℓ_pos
  have hgain := (equilibrium_iff_no_link_gain B hR).1 hEq
  have hq : ∀ u, IsRestFrame u → B.curvQuad u = 0 := by
    intro u hu
    have h := hD u hu
    rw [ExchangeBall.deltaA, hgain u hu] at h
    simp only [Int.cast_zero, mul_zero] at h
    have : areaDeficitCoefficient d B.ℓ * B.curvQuad u = 0 := by linarith
    exact (mul_eq_zero.mp this).resolve_left hcoef.ne'
  have hM := symm_eq_smul_of_restFrame_bounded hd _ B.curvQuad_symm 0
    fun u hu => by have := hq u hu; simp only [ExchangeBall.curvQuad] at this; rw [this, abs_zero]
  have h00 : (B.einstein + B.referenceCurvature • minkowskiMatrix d) (z0 hd) (z0 hd) = 0 := by
    have := hq _ (isRestFrame_time hd)
    rwa [ExchangeBall.curvQuad, basisVec_dotProduct_mulVec] at this
  rw [hM, h00, neg_zero, zero_smul]

end Ball

/-! ## §7. What crosses, and finite changes of a finite matter sector -/

section Crossing

variable {A B : Type*} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]

/-- The mutual information of the link and matter sectors of a region's state. -/
def mutualInfo (ρ : DensityMatrix (A × B)) : ℝ :=
  vonNeumannEntropy (margL ρ) + vonNeumannEntropy (margM ρ) - vonNeumannEntropy ρ

/-- **THEOREM**. A product state has zero mutual information. -/
theorem mutualInfo_kron (ρL : DensityMatrix A) (ρM : DensityMatrix B) :
    mutualInfo (kronDensity ρL ρM) = 0 := by
  have hL : margL (kronDensity ρL ρM) = ρL := DensityMatrix.ext (by
    show partialTraceRight (ρL.mat ⊗ₖ ρM.mat) = ρL.mat
    rw [partialTraceRight_kron, ρM.trace_eq_one, one_smul])
  have hM : margM (kronDensity ρL ρM) = ρM := DensityMatrix.ext (by
    show partialTraceLeft (ρL.mat ⊗ₖ ρM.mat) = ρM.mat
    rw [partialTraceLeft_kron, ρL.trace_eq_one, one_smul])
  rw [mutualInfo, hL, hM, entropy_kron, sub_self]

/-- **THEOREM** (the balance of the two sectors, any change). For any two states of the region,
`ΔS_links + ΔS_matter = ΔS_region + ΔI`. With no crossing, `ΔS_region = 0`
(`region_entropy_blind`); with a crossing it is what crossed (`CutEntropy.crossing_entropy`). -/
theorem sectors_balance (ρ σ : DensityMatrix (A × B)) :
    (vonNeumannEntropy (margL σ) - vonNeumannEntropy (margL ρ)) +
        (vonNeumannEntropy (margM σ) - vonNeumannEntropy (margM ρ)) =
      (vonNeumannEntropy σ - vonNeumannEntropy ρ) + (mutualInfo σ - mutualInfo ρ) := by
  unfold mutualInfo; ring

end Crossing

section FiniteCharge

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

open Unification.EntanglementEquilibrium
open Unification.Jacobson (minkowskiMatrix)

/-- **THEOREM**. Every entry of a density matrix has norm at most `1`. -/
theorem entry_norm_le_one (σ : DensityMatrix ι) (i j : ι) : ‖σ.mat i j‖ ≤ 1 := by
  have hp : Quantum.purity σ.mat ≤ 1 :=
    PageCurve.purity_le_one_of_density σ.posSemidef σ.trace_eq_one
  rw [Quantum.purity_eq_sum_norm_sq] at hp
  have h1 : ‖σ.mat i j‖ ^ 2 ≤ ∑ i, ∑ j, ‖σ.mat i j‖ ^ 2 :=
    (Finset.single_le_sum (f := fun j => ‖σ.mat i j‖ ^ 2) (fun _ _ => sq_nonneg _)
      (Finset.mem_univ j)).trans
    (Finset.single_le_sum (f := fun i => ∑ j, ‖σ.mat i j‖ ^ 2)
      (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) (Finset.mem_univ i))
  nlinarith [norm_nonneg (σ.mat i j)]

/-- **THEOREM** (a finite sector carries a bounded charge). For every state `σ` and every `K`,
`|Re tr(σ K)| ≤ Σ_{ij} ‖K_ji‖`. -/
theorem charge_bound (σ : DensityMatrix ι) (K : Matrix ι ι ℂ) :
    |(σ.mat * K).trace.re| ≤ ∑ i, ∑ j, ‖K j i‖ := by
  refine (Complex.abs_re_le_norm _).trans ?_
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => (norm_sum_le _ _).trans
    (Finset.sum_le_sum fun j _ => ?_))
  rw [norm_mul]
  calc ‖σ.mat i j‖ * ‖K j i‖ ≤ 1 * ‖K j i‖ :=
        mul_le_mul_of_nonneg_right (entry_norm_le_one σ i j) (norm_nonneg _)
    _ = ‖K j i‖ := one_mul _

/-- **THEOREM** (obstruction at the finite rung: finite changes of a finite matter sector carry only
vacuum energy). Suppose that in every rest frame `u` some state `σ_u` of a finite matter sector
changes the charge `K` from its value at `ρ` by `coef · (T_ab u^a u^b + X)`, `coef > 0`
(`BallModularEnergy` for finite, not first-order, changes). Then `T_ab` is a multiple of `g_ab`:
the boosted energy density grows without bound, and a finite sector's charge cannot. -/
theorem finite_charge_forces_vacuum {d : ℕ} (hd : 2 ≤ d) (T : Matrix (Fin d) (Fin d) ℝ)
    (hT : T.IsSymm) (X coef : ℝ) (hcoef : 0 < coef) (ρ : DensityMatrix ι) (K : Matrix ι ι ℂ)
    (σ : (Fin d → ℝ) → DensityMatrix ι)
    (h : ∀ u, IsRestFrame u →
      ((σ u).mat * K).trace.re - (ρ.mat * K).trace.re = coef * (u ⬝ᵥ (T *ᵥ u) + X)) :
    ∃ c : ℝ, T = c • minkowskiMatrix d := by
  set C := ∑ i, ∑ j, ‖K j i‖
  refine ⟨_, symm_eq_smul_of_restFrame_bounded hd T hT (2 * C / coef + |X|) fun u hu => ?_⟩
  have h1 := h u hu
  have hb : |((σ u).mat * K).trace.re - (ρ.mat * K).trace.re| ≤ 2 * C := by
    have := charge_bound (σ u) K
    have := charge_bound ρ K
    calc _ ≤ |((σ u).mat * K).trace.re| + |(ρ.mat * K).trace.re| := abs_sub _ _
      _ ≤ 2 * C := by linarith
  rw [h1, abs_mul, abs_of_pos hcoef] at hb
  have hq : |u ⬝ᵥ (T *ᵥ u) + X| ≤ 2 * C / coef := by
    rw [le_div_iff₀ hcoef]; linarith
  calc |u ⬝ᵥ (T *ᵥ u)| = |(u ⬝ᵥ (T *ᵥ u) + X) - X| := by ring_nf
    _ ≤ |u ⬝ᵥ (T *ᵥ u) + X| + |X| := abs_sub _ _
    _ ≤ 2 * C / coef + |X| := by linarith

end FiniteCharge

/-! ## §8. Witness: two qubits in the ball, one outside -/

namespace Witness

open Unification.EntanglementSharedStructure (IsPureState IsUnitary reducedLeft reducedLeft_mat
  localUnitary_isPureState)

/-- A qubit. -/
abbrev Q := Fin 2

/-- The whole across the cut. The ball holds a link end `a` and a matter mode `m` (index `(a, m)`);
the outside holds the link's other end `b`. The link `(a, b)` is maximally entangled and `m` is in
`|0⟩`: amplitude `1/√2` at `a = b, m = 0`. -/
def wC : Matrix (Q × Q) Q ℂ :=
  Matrix.of fun p z => if p.2 = 0 ∧ p.1 = z then (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) else 0

/-- The swap of the link end `a` and the matter mode `m`: a reversible change inside the ball. -/
def swapU : Matrix (Q × Q) (Q × Q) ℂ := Matrix.of fun p q => if p = q.swap then 1 else 0

/-- The ball's state before: `(1/2) 1 ⊗ |0⟩⟨0|`. -/
def beforeMat : Matrix (Q × Q) (Q × Q) ℂ :=
  diagonal fun p => if p.2 = 0 then ((1/2 : ℝ) : ℂ) else 0

theorem sq_inv_sqrt_two : (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) = ((1/2 : ℝ) : ℂ) := by
  rw [← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt (by norm_num), one_div]

theorem sq_inv_sqrt_two' : ((Real.sqrt 2 : ℂ))⁻¹ * ((Real.sqrt 2 : ℂ))⁻¹ = 2⁻¹ := by
  have := sq_inv_sqrt_two; push_cast at this; simpa using this

theorem sqrt_two_sq' : ((Real.sqrt 2 : ℂ)) ^ 2 = 2 := by
  rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]; norm_num

theorem inv_sqrt_two_sq : ((Real.sqrt 2 : ℂ))⁻¹ ^ 2 = 2⁻¹ := by
  rw [inv_pow, sqrt_two_sq']

theorem wC_mul : wC * wCᴴ = beforeMat := by
  ext ⟨x, y⟩ ⟨x', y'⟩
  fin_cases x <;> fin_cases y <;> fin_cases x' <;> fin_cases y' <;>
    simp [wC, beforeMat, Matrix.mul_apply, Fin.sum_univ_two, sq_inv_sqrt_two']

theorem swapU_unitary : swapUᴴ * swapU = 1 := by
  ext ⟨x, y⟩ ⟨x', y'⟩
  fin_cases x <;> fin_cases y <;> fin_cases x' <;> fin_cases y' <;>
    simp [swapU, Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two, Matrix.one_apply]

theorem wC_pure : IsPureState wC := by
  unfold IsPureState
  rw [wC_mul, beforeMat, trace_diagonal]
  simp [Fintype.sum_prod_type, Fin.sum_univ_two]

/-- The ball's state after the swap: `|0⟩⟨0| ⊗ (1/2) 1`. -/
def afterMat : Matrix (Q × Q) (Q × Q) ℂ :=
  diagonal fun p => if p.1 = 0 then ((1/2 : ℝ) : ℂ) else 0

theorem swap_before : swapU * beforeMat * swapUᴴ = afterMat := by
  ext ⟨x, y⟩ ⟨x', y'⟩
  fin_cases x <;> fin_cases y <;> fin_cases x' <;> fin_cases y' <;>
    simp [swapU, beforeMat, afterMat, Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two]

theorem pt_before_L : partialTraceRight beforeMat = diagonal fun _ => ((1/2 : ℝ) : ℂ) := by
  ext x x'
  fin_cases x <;> fin_cases x' <;> simp [beforeMat, partialTraceRight, Fin.sum_univ_two]
theorem pt_before_M : partialTraceLeft beforeMat = diagonal fun y => (((if y = 0 then 1 else 0 : ℝ)) : ℂ) := by
  ext x x'
  fin_cases x <;> fin_cases x' <;> simp [beforeMat, partialTraceLeft, Fin.sum_univ_two]; norm_num
theorem pt_after_L : partialTraceRight afterMat = diagonal fun y => (((if y = 0 then 1 else 0 : ℝ)) : ℂ) := by
  ext x x'
  fin_cases x <;> fin_cases x' <;> simp [afterMat, partialTraceRight, Fin.sum_univ_two]; norm_num
theorem pt_after_M : partialTraceLeft afterMat = diagonal fun _ => ((1/2 : ℝ) : ℂ) := by
  ext x x'
  fin_cases x <;> fin_cases x' <;> simp [afterMat, partialTraceLeft, Fin.sum_univ_two]

theorem swapU_unitary' : IsUnitary swapU := by
  refine ⟨?_, swapU_unitary⟩
  ext ⟨x, y⟩ ⟨x', y'⟩
  fin_cases x <;> fin_cases y <;> fin_cases x' <;> fin_cases y' <;>
    simp [swapU, Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two, Matrix.one_apply]

theorem one_unitary : IsUnitary (1 : Matrix Q Q ℂ) := by
  constructor <;> simp

/-- The ball's state before, as the reduced state of the whole. -/
def ballBefore : DensityMatrix (Q × Q) := reducedLeft wC wC_pure
/-- The ball's state after the swap, as the reduced state of the whole. -/
def ballAfter : DensityMatrix (Q × Q) :=
  reducedLeft (swapU * wC * (1 : Matrix Q Q ℂ)ᵀ)
    (localUnitary_isPureState swapU_unitary' one_unitary wC_pure)

theorem ballBefore_mat : ballBefore.mat = beforeMat := by rw [ballBefore, reducedLeft_mat, wC_mul]
theorem ballAfter_mat : ballAfter.mat = afterMat := by
  rw [ballAfter, reducedLeft_local wC_pure swapU_unitary' one_unitary, reducedLeft_mat, wC_mul,
    swap_before]

theorem entropy_diag {ι : Type*} [Fintype ι] [DecidableEq ι] (ρ : DensityMatrix ι) (d : ι → ℝ)
    (h : ρ.mat = diagonal fun i => (d i : ℂ)) : vonNeumannEntropy ρ = ∑ i, Real.negMulLog (d i) := by
  have hD : (diagonal fun i => (d i : ℂ)).IsHermitian := by
    rw [isHermitian_diagonal_iff]; intro i; exact Complex.conj_ofReal _
  rw [vonNeumannEntropy_eq_specEntropy,
    specEntropy_congr _ hD h,
    specEntropy_diagonal d hD]

theorem negMulLog_half_two : Real.negMulLog (1/2) + Real.negMulLog (1/2) = Real.log 2 := by
  rw [Real.negMulLog, one_div, Real.log_inv]; ring

theorem S_before_L : vonNeumannEntropy (margL ballBefore) = Real.log 2 := by
  rw [entropy_diag _ (fun _ => 1/2) (by rw [margL]; simp only; rw [ballBefore_mat, pt_before_L]),
    Fin.sum_univ_two, negMulLog_half_two]
theorem S_before_M : vonNeumannEntropy (margM ballBefore) = 0 := by
  rw [entropy_diag _ _ (by rw [margM]; simp only; rw [ballBefore_mat, pt_before_M]),
    Fin.sum_univ_two]
  simp
theorem S_after_L : vonNeumannEntropy (margL ballAfter) = 0 := by
  rw [entropy_diag _ _ (by rw [margL]; simp only; rw [ballAfter_mat, pt_after_L]),
    Fin.sum_univ_two]
  simp
theorem S_after_M : vonNeumannEntropy (margM ballAfter) = Real.log 2 := by
  rw [entropy_diag _ (fun _ => 1/2) (by rw [margM]; simp only; rw [ballAfter_mat, pt_after_M]),
    Fin.sum_univ_two, negMulLog_half_two]
theorem S_before : vonNeumannEntropy ballBefore = Real.log 2 := by
  rw [entropy_diag _ (fun p => if p.2 = 0 then 1/2 else 0)
    (by rw [ballBefore_mat, beforeMat]; congr 1; funext p; split_ifs <;> simp)]
  simp [Fintype.sum_prod_type, Fin.sum_univ_two]
  rw [Real.negMulLog, Real.log_inv]; ring

/-- The half swap `(1 + i SWAP)/√2`. -/
def halfU : Matrix (Q × Q) (Q × Q) ℂ := Matrix.of fun p q =>
  ((Real.sqrt 2 : ℂ))⁻¹ * ((if p = q then 1 else 0) + Complex.I * (if p = q.swap then 1 else 0))

theorem halfU_unitary : IsUnitary halfU := by
  constructor <;>
  · ext ⟨x, y⟩ ⟨x', y'⟩
    fin_cases x <;> fin_cases y <;> fin_cases x' <;> fin_cases y' <;>
      simp [halfU, Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two, Matrix.one_apply] <;>
      ring_nf <;> simp [sqrt_two_sq'] <;> norm_num

/-- The whole after the half swap: amplitudes `(δ_{m0}δ_{ab} + i δ_{a0}δ_{mb})/2`. -/
def midC : Matrix (Q × Q) Q ℂ := Matrix.of fun p z =>
  (1/2 : ℂ) * ((if p.2 = 0 ∧ p.1 = z then 1 else 0) + Complex.I * (if p.1 = 0 ∧ p.2 = z then 1 else 0))

theorem halfU_wC : halfU * wC * (1 : Matrix Q Q ℂ)ᵀ = midC := by
  rw [Matrix.transpose_one, Matrix.mul_one]
  ext ⟨x, y⟩ z
  fin_cases x <;> fin_cases y <;> fin_cases z <;>
    simp [halfU, wC, midC, Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two] <;>
    ring_nf <;> simp [inv_sqrt_two_sq, sqrt_two_sq'] <;> ring

/-- The ball's state after the half swap, as a matrix. -/
def midMat : Matrix (Q × Q) (Q × Q) ℂ := midC * midCᴴ

theorem pt_mid_L : partialTraceRight midMat = diagonal fun x => (((if x = 0 then 3/4 else 1/4 : ℝ)) : ℂ) := by
  ext x x'
  fin_cases x <;> fin_cases x' <;>
    simp [midMat, midC, partialTraceRight, Matrix.mul_apply, Fin.sum_univ_two] <;> ring_nf <;>
    simp <;> norm_num
theorem pt_mid_M : partialTraceLeft midMat = diagonal fun x => (((if x = 0 then 3/4 else 1/4 : ℝ)) : ℂ) := by
  ext x x'
  fin_cases x <;> fin_cases x' <;>
    simp [midMat, midC, partialTraceLeft, Matrix.mul_apply, Fin.sum_univ_two] <;> ring_nf <;>
    simp <;> norm_num

/-- The ball's state after the half swap. -/
def ballMid : DensityMatrix (Q × Q) :=
  reducedLeft (halfU * wC * (1 : Matrix Q Q ℂ)ᵀ)
    (localUnitary_isPureState halfU_unitary one_unitary wC_pure)

theorem ballMid_mat : ballMid.mat = midMat := by rw [ballMid, reducedLeft_mat, halfU_wC]; rfl

theorem S_mid : vonNeumannEntropy ballMid = Real.log 2 := by
  rw [ballMid, region_entropy_blind wC_pure halfU_unitary one_unitary]; exact S_before

theorem negMulLog_quarter : Real.negMulLog (3/4) + Real.negMulLog (1/4) =
    2 * Real.log 2 - 3/4 * Real.log 3 := by
  have h4 : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4:ℝ) = 2^2 by norm_num, Real.log_pow]; norm_num
  rw [Real.negMulLog, Real.negMulLog, Real.log_div (by norm_num) (by norm_num),
    Real.log_div (by norm_num) (by norm_num), h4, Real.log_one]
  ring

theorem S_mid_L : vonNeumannEntropy (margL ballMid) = 2 * Real.log 2 - 3/4 * Real.log 3 := by
  rw [entropy_diag _ _ (by rw [margL]; simp only; rw [ballMid_mat, pt_mid_L]), Fin.sum_univ_two]
  simpa using negMulLog_quarter
theorem S_mid_M : vonNeumannEntropy (margM ballMid) = 2 * Real.log 2 - 3/4 * Real.log 3 := by
  rw [entropy_diag _ _ (by rw [margM]; simp only; rw [ballMid_mat, pt_mid_M]), Fin.sum_univ_two]
  simpa using negMulLog_quarter

theorem mid_mutual_pos : 0 < vonNeumannEntropy (margL ballMid) + vonNeumannEntropy (margM ballMid) -
    vonNeumannEntropy ballMid := by
  rw [S_mid_L, S_mid_M, S_mid]
  have h : Real.log 3 < 2 * Real.log 2 := by
    rw [← Real.log_rpow (by norm_num)]; exact Real.log_lt_log (by norm_num) (by norm_num)
  linarith

theorem swap_tangent_L : partialTraceRight (tangent swapU beforeMat) = 0 := by
  ext x x'
  fin_cases x <;> fin_cases x' <;>
    simp [tangent, swapU, beforeMat, partialTraceRight, Matrix.mul_apply, Fintype.sum_prod_type,
      Fin.sum_univ_two]
theorem swap_tangent_M : partialTraceLeft (tangent swapU beforeMat) = 0 := by
  ext x x'
  fin_cases x <;> fin_cases x' <;>
    simp [tangent, swapU, beforeMat, partialTraceLeft, Matrix.mul_apply, Fintype.sum_prod_type,
      Fin.sum_univ_two]

/-- **THEOREM** (witness, exact). Links maximally entangled across a cut; the swap of the held link
end with a matter mode inside the ball (a reversible change inside the ball) lowers the link
sector's entropy by exactly one link's entanglement `ln 2` and raises the matter sector's by
exactly the same, while the ball's entropy is unchanged. -/
theorem witness_exact :
    vonNeumannEntropy (margL ballAfter) - vonNeumannEntropy (margL ballBefore) =
        -CutEntropy.linkEntropy (CutEntropy.maxEntLink Q) ∧
      vonNeumannEntropy (margM ballAfter) - vonNeumannEntropy (margM ballBefore) =
        CutEntropy.linkEntropy (CutEntropy.maxEntLink Q) ∧
      vonNeumannEntropy ballAfter = vonNeumannEntropy ballBefore := by
  have hE : CutEntropy.linkEntropy (CutEntropy.maxEntLink Q) = Real.log 2 := by
    rw [CutEntropy.linkEntropy_maxEnt]; simp
  refine ⟨?_, ?_, ?_⟩
  · rw [S_after_L, S_before_L, hE]; ring
  · rw [S_after_M, S_before_M, hE]; ring
  · rw [ballAfter, region_entropy_blind wC_pure swapU_unitary' one_unitary]; rfl

/-- **THEOREM** (witness, half way). After the half swap `(1 + i SWAP)/√2` the ball's entropy is
still `ln 2`, but the two sectors are correlated: `S_links + S_matter` exceeds its starting value
`ln 2` by `3 ln 2 − (3/2) ln 3 > 0`, the mutual information of the two sectors. On the way the
equality `ΔS_links + ΔS_matter = 0` fails; it holds at the end, where the state is a product
again. -/
theorem witness_half_swap :
    vonNeumannEntropy ballMid = vonNeumannEntropy ballBefore ∧
      vonNeumannEntropy (margL ballBefore) + vonNeumannEntropy (margM ballBefore) <
        vonNeumannEntropy (margL ballMid) + vonNeumannEntropy (margM ballMid) := by
  refine ⟨by rw [S_mid, S_before], ?_⟩
  have := mid_mutual_pos
  rw [S_before_L, S_before_M, add_zero]
  rw [S_mid] at this
  linarith

/-- **THEOREM** (witness, first order). The tangent `i[SWAP, ρ]` of the swap at the product reference
moves neither sector at first order: both of its marginals are `0`. -/
theorem witness_first_order :
    partialTraceRight (tangent swapU beforeMat) = 0 ∧
      partialTraceLeft (tangent swapU beforeMat) = 0 :=
  ⟨swap_tangent_L, swap_tangent_M⟩

end Witness

end

end Unification.RegistrationCore.CutStationarity

#print axioms Unification.RegistrationCore.CutStationarity.trace_tangent
#print axioms Unification.RegistrationCore.CutStationarity.trace_tangent_mul_of_commute
#print axioms Unification.RegistrationCore.CutStationarity.modHam_commute
#print axioms Unification.RegistrationCore.CutStationarity.tangent_modEnergy_zero
#print axioms Unification.RegistrationCore.CutStationarity.tangent_entropy_hasDerivAt
#print axioms Unification.RegistrationCore.CutStationarity.tangent_boost_zero
#print axioms Unification.RegistrationCore.CutStationarity.entropy_conj
#print axioms Unification.RegistrationCore.CutStationarity.ew_of_scalar
#print axioms Unification.RegistrationCore.CutStationarity.modHam_of_scalar
#print axioms Unification.RegistrationCore.CutStationarity.scalar_entropy_hasDerivAt
#print axioms Unification.RegistrationCore.CutStationarity.partialTraceLeft_apply
#print axioms Unification.RegistrationCore.CutStationarity.partialTraceRight_apply
#print axioms Unification.RegistrationCore.CutStationarity.partialTraceLeft_add_smul
#print axioms Unification.RegistrationCore.CutStationarity.partialTraceRight_add_smul
#print axioms Unification.RegistrationCore.CutStationarity.partialTraceLeft_kron
#print axioms Unification.RegistrationCore.CutStationarity.partialTraceRight_kron
#print axioms Unification.RegistrationCore.CutStationarity.partialTraceLeft_mul_kron
#print axioms Unification.RegistrationCore.CutStationarity.partialTraceLeft_kron_mul
#print axioms Unification.RegistrationCore.CutStationarity.partialTraceRight_mul_kron
#print axioms Unification.RegistrationCore.CutStationarity.partialTraceRight_kron_mul
#print axioms Unification.RegistrationCore.CutStationarity.partialTraceLeft_tangent
#print axioms Unification.RegistrationCore.CutStationarity.partialTraceRight_tangent
#print axioms Unification.RegistrationCore.CutStationarity.reversible_inside_stationary
#print axioms Unification.RegistrationCore.CutStationarity.reachable_matter_iff
#print axioms Unification.RegistrationCore.CutStationarity.reducedLeft_local
#print axioms Unification.RegistrationCore.CutStationarity.region_entropy_blind
#print axioms Unification.RegistrationCore.CutStationarity.entropy_kron
#print axioms Unification.RegistrationCore.CutStationarity.finite_equilibrium
#print axioms Unification.RegistrationCore.CutStationarity.entropy_of_scalar
#print axioms Unification.RegistrationCore.CutStationarity.finite_sign
#print axioms Unification.RegistrationCore.CutStationarity.finite_modEnergy_rises
#print axioms Unification.RegistrationCore.CutStationarity.link_sector_stationary
#print axioms Unification.RegistrationCore.CutStationarity.state_reading_equilibrium_iff
#print axioms Unification.RegistrationCore.CutStationarity.maxEnt_end_scalar
#print axioms Unification.RegistrationCore.CutStationarity.reversibleInside_iff_joint
#print axioms Unification.RegistrationCore.CutStationarity.deltaS_matter_zero
#print axioms Unification.RegistrationCore.CutStationarity.deltaK_zero
#print axioms Unification.RegistrationCore.CutStationarity.equilibrium_iff_no_link_gain
#print axioms Unification.RegistrationCore.CutStationarity.reversible_inside_forces_vacuum
#print axioms Unification.RegistrationCore.CutStationarity.reversible_inside_einstein
#print axioms Unification.RegistrationCore.CutStationarity.mutualInfo_kron
#print axioms Unification.RegistrationCore.CutStationarity.sectors_balance
#print axioms Unification.RegistrationCore.CutStationarity.entry_norm_le_one
#print axioms Unification.RegistrationCore.CutStationarity.charge_bound
#print axioms Unification.RegistrationCore.CutStationarity.finite_charge_forces_vacuum
#print axioms Unification.RegistrationCore.CutStationarity.Witness.sq_inv_sqrt_two
#print axioms Unification.RegistrationCore.CutStationarity.Witness.sq_inv_sqrt_two'
#print axioms Unification.RegistrationCore.CutStationarity.Witness.sqrt_two_sq'
#print axioms Unification.RegistrationCore.CutStationarity.Witness.inv_sqrt_two_sq
#print axioms Unification.RegistrationCore.CutStationarity.Witness.wC_mul
#print axioms Unification.RegistrationCore.CutStationarity.Witness.swapU_unitary
#print axioms Unification.RegistrationCore.CutStationarity.Witness.wC_pure
#print axioms Unification.RegistrationCore.CutStationarity.Witness.swap_before
#print axioms Unification.RegistrationCore.CutStationarity.Witness.pt_before_L
#print axioms Unification.RegistrationCore.CutStationarity.Witness.pt_before_M
#print axioms Unification.RegistrationCore.CutStationarity.Witness.pt_after_L
#print axioms Unification.RegistrationCore.CutStationarity.Witness.pt_after_M
#print axioms Unification.RegistrationCore.CutStationarity.Witness.swapU_unitary'
#print axioms Unification.RegistrationCore.CutStationarity.Witness.one_unitary
#print axioms Unification.RegistrationCore.CutStationarity.Witness.ballBefore_mat
#print axioms Unification.RegistrationCore.CutStationarity.Witness.ballAfter_mat
#print axioms Unification.RegistrationCore.CutStationarity.Witness.entropy_diag
#print axioms Unification.RegistrationCore.CutStationarity.Witness.negMulLog_half_two
#print axioms Unification.RegistrationCore.CutStationarity.Witness.S_before_L
#print axioms Unification.RegistrationCore.CutStationarity.Witness.S_before_M
#print axioms Unification.RegistrationCore.CutStationarity.Witness.S_after_L
#print axioms Unification.RegistrationCore.CutStationarity.Witness.S_after_M
#print axioms Unification.RegistrationCore.CutStationarity.Witness.S_before
#print axioms Unification.RegistrationCore.CutStationarity.Witness.halfU_unitary
#print axioms Unification.RegistrationCore.CutStationarity.Witness.halfU_wC
#print axioms Unification.RegistrationCore.CutStationarity.Witness.pt_mid_L
#print axioms Unification.RegistrationCore.CutStationarity.Witness.pt_mid_M
#print axioms Unification.RegistrationCore.CutStationarity.Witness.ballMid_mat
#print axioms Unification.RegistrationCore.CutStationarity.Witness.S_mid
#print axioms Unification.RegistrationCore.CutStationarity.Witness.negMulLog_quarter
#print axioms Unification.RegistrationCore.CutStationarity.Witness.S_mid_L
#print axioms Unification.RegistrationCore.CutStationarity.Witness.S_mid_M
#print axioms Unification.RegistrationCore.CutStationarity.Witness.mid_mutual_pos
#print axioms Unification.RegistrationCore.CutStationarity.Witness.swap_tangent_L
#print axioms Unification.RegistrationCore.CutStationarity.Witness.swap_tangent_M
#print axioms Unification.RegistrationCore.CutStationarity.Witness.witness_exact
#print axioms Unification.RegistrationCore.CutStationarity.Witness.witness_half_swap
#print axioms Unification.RegistrationCore.CutStationarity.Witness.witness_first_order
