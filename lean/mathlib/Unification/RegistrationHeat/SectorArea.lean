import Unification.RegistrationHeat.UnboundedModes
import Unification.RegistrationHeat.KrausConvex

/-!
# When a link's entanglement moves into matter: `SectorIsArea` in an explicit exchange model

Section AP of `docs/REGISTRATION_HEAT.md`. Rung: finite cuts (density matrices on finite index
types), as in Z, AD and AH. Standard results appear as labelled formalisations.

**§1. The swap model (step 1).** A ball holds `k` link ends `K` (each the inside end of a maximally
entangled cut link, so maximally mixed, `maxMixed`) and matter `P × W` in a state `ρ`, `P ≅ K`. The
swap `(a, (p, w)) ↦ (p, (a, w))` is a unitary of the ball (`swapU`, `swapU_unitary`). Exactly:
`after_links` (the ends now hold `ρ_P`), `after_matter` (the matter is `1/|K| ⊗ ρ_W`),
`swap_deltaS_links` (`ΔS_links = S(ρ_P) − ln|K|`), `swap_deltaS_matter`
(`ΔS_matter = ln|K| + S(ρ_W) − S(ρ)`), `swap_ball` (the ball's entropy is unchanged),
`swap_balance` (`ΔS_links + ΔS_matter = I(P : W)_ρ`), `swap_sectorIsArea_iff` (`ΔS_links = −ln|K|`
exactly when `ρ_P` is pure), `swap_k_links` (for `K = S^k`: `−kE + S(ρ_P)`), `spectator_links`.
With the outside partners `O` (`outsideBefore`, `outsideAfter`, `outsideBefore_marginals`,
`outsideAfter_marginals`): the swap carries the end's state with the outside, `Φ`, over to `P`, and
leaves the end in `ρ_P` uncorrelated with the outside.

**§4a. Subadditivity for faithful marginals.** `matrixLog_kron`, `modEnergy_kron`,
`mutualInfo_eq_relEnt` (`I(σ) = D(σ ‖ σ_A ⊗ σ_B)`), `mutualInfo_nonneg`: formalisation of the
standard fact, for faithful marginals.

**§3–§4. A general reversible change of the ball.** `SectorBall`: AH's ball with the end state any
joint state (product or correlated) and no link gain. `kEff = −ΔS_links/E`. THEOREMS, no
hypothesis: `balance_corr` (`ΔS_links + ΔS_matter = I`), `kEff_equation`
(`E k_eff = Q − D − I`), `ball_entropy_const`. With the reduced hypothesis `SectorDeficit τ`
(the geometry's deficit is `a · k_eff` to within `τ`) and `BallModularEnergy`:
`einstein_identity`, `einstein_remainder` (`≤ (τ + (a/E)|D + I|)/coef`), `einstein_signed`
(one-sided when `I ≥ 0`), `einstein_relative` (no `E/Q` term), `einstein_of_uniform`,
`einstein_of_loss` (any link count `k` with `E k = Q − R`). The cross-boundary count
`kCross = −(ΔS_links − I/2)/E` (`kCross_equation`: `E k_× = Q − D − I/2`; `einstein_cross`).
`readingB_no_gravity`: if the geometry tracked the boundary's total entanglement, `G + λg ∝ g`
whatever the matter.

**§2–§3 on AH's ball.** `WholeLinkBallExt.toSectorBall`; `kEff_equation` (`E k_eff = Q − D`, no
hypothesis); `sectorIsArea_iff` (`SectorIsArea ⇔ k_eff = −linkGain` in every rest frame);
`sectorDeficit_of` (`SectorIsArea` + `LinkDeficit τ` ⇒ `SectorDeficit τ`); `einstein_remainder_eff`;
`einstein_relative_eff`.

**§4b. The half swap.** `half_swap_kEff`: AD's half swap moves `k_eff = (3/4) log₂ 3 − 1 ∈ (0, 1)`
of a link, and `E k_eff = ΔS_matter − I`.

Named hypotheses: `SectorDeficit τ` (new; the reduced form of `SectorIsArea`), `BallModularEnergy`
(as in AH), `ModularIsBoost` (a field).
-/

namespace Unification.RegistrationCore.SectorArea

open MeasurementAsErasure Matrix
open Unification.RegistrationCore.ModularFlow
open Unification.RegistrationCore.EntropyFirstLaw
open Unification.RegistrationCore.CutStationarity
open scoped Kronecker ComplexOrder

set_option linter.unusedSectionVars false

noncomputable section

/-! ## §1. The swap model -/

section Swap

variable {K W : Type*} [Fintype K] [DecidableEq K] [Nonempty K] [Fintype W] [DecidableEq W]

/-- The maximally mixed state `(1/|K|) · 1`: the held ends of maximally entangled cut links
(`CutStationarity.maxEnt_end_scalar`). -/
def maxMixed (K : Type*) [Fintype K] [DecidableEq K] [Nonempty K] : DensityMatrix K where
  mat := (((Fintype.card K : ℝ)⁻¹ : ℝ) : ℂ) • (1 : Matrix K K ℂ)
  posSemidef := PosSemidef.one.smul (by
    have : (0 : ℝ) ≤ (Fintype.card K : ℝ)⁻¹ := by positivity
    exact_mod_cast this)
  trace_eq_one := by
    rw [trace_smul, trace_one, smul_eq_mul]
    push_cast
    exact inv_mul_cancel₀ (by exact_mod_cast Fintype.card_ne_zero)

/-- **THEOREM**. `S((1/|K|) · 1) = ln |K|`. -/
theorem entropy_maxMixed : vonNeumannEntropy (maxMixed K) = Real.log (Fintype.card K) :=
  entropy_of_scalar (maxMixed K) _ rfl

/-- The swap of the link ends `K` with the matter subsystem `P ≅ K`, on the ball
`K × (P × W)`: `(a, (p, w)) ↦ (p, (a, w))`. -/
def swapEquiv (K W : Type*) : K × (K × W) ≃ K × (K × W) where
  toFun x := (x.2.1, (x.1, x.2.2))
  invFun x := (x.2.1, (x.1, x.2.2))
  left_inv _ := rfl
  right_inv _ := rfl

/-- The swap as a unitary of the ball (a permutation matrix). -/
def swapU (K W : Type*) [Fintype K] [DecidableEq K] [Fintype W] [DecidableEq W] :
    Matrix (K × (K × W)) (K × (K × W)) ℂ :=
  (1 : Matrix (K × (K × W)) (K × (K × W)) ℂ).submatrix (swapEquiv K W) id

theorem swapU_conj (X : Matrix (K × (K × W)) (K × (K × W)) ℂ) :
    swapU K W * X * (swapU K W)ᴴ = X.submatrix (swapEquiv K W) (swapEquiv K W) := by
  ext i j
  simp [swapU, Matrix.mul_apply, Matrix.one_apply, Matrix.submatrix_apply]

theorem swapU_unitary : (swapU K W)ᴴ * swapU K W = 1 := by
  ext i j
  simp only [swapU, Matrix.mul_apply, Matrix.one_apply, Matrix.submatrix_apply,
    Matrix.conjTranspose_apply, id]
  simp [eq_comm]
  rw [Equiv.sum_comp (swapEquiv K W) (fun y => if j = y then (if i = y then (1 : ℂ) else 0) else 0)]
  simp [Finset.sum_ite_eq]

theorem swapEquiv_involutive (x : K × (K × W)) : swapEquiv K W (swapEquiv K W x) = x := rfl

/-- The ball before the move: `k` held link ends, maximally mixed (each the inside end of a
maximally entangled cut link), and the matter `P × W` in a state `ρ`. -/
def before (ρ : DensityMatrix (K × W)) : DensityMatrix (K × (K × W)) := kronDensity (maxMixed K) ρ

/-- The ball after the swap of the ends `K` with the matter subsystem `P`. -/
def after (ρ : DensityMatrix (K × W)) : DensityMatrix (K × (K × W)) :=
  unitaryConjDensity swapU_unitary (before ρ)

theorem after_mat (ρ : DensityMatrix (K × W)) :
    (after ρ).mat = (before ρ).mat.submatrix (swapEquiv K W) (swapEquiv K W) :=
  swapU_conj _

theorem after_apply (ρ : DensityMatrix (K × W)) (a a' p p' : K) (w w' : W) :
    (after ρ).mat (a, (p, w)) (a', (p', w')) =
      (((Fintype.card K : ℝ)⁻¹ : ℝ) : ℂ) * (if p = p' then 1 else 0) * ρ.mat (a, w) (a', w') := by
  rw [after_mat]
  simp [before, kronDensity, maxMixed, swapEquiv, Matrix.one_apply]

theorem card_inv_mul : (((Fintype.card K : ℝ)⁻¹ : ℝ) : ℂ) * (Fintype.card K : ℂ) = 1 := by
  push_cast
  exact inv_mul_cancel₀ (by exact_mod_cast Fintype.card_ne_zero)

/-- **THEOREM** (step 1(a), the link ends after the swap). The `k` ends hold exactly what the matter
subsystem `P` held: the link sector's state is `ρ_P = tr_W ρ`. -/
theorem after_links (ρ : DensityMatrix (K × W)) : margL (after ρ) = margL ρ := by
  apply DensityMatrix.ext
  ext a a'
  simp only [margL, partialTraceRight_apply, Fintype.sum_prod_type, after_apply,
    ite_true, mul_one, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul]
  rw [← mul_assoc, card_inv_mul, one_mul]

/-- **THEOREM** (step 1(b), the matter after the swap). The subsystem `P` is maximally mixed (it now
holds the inside ends of the links) and uncorrelated with `W`, which keeps `ρ_W = tr_P ρ`. -/
theorem after_matter (ρ : DensityMatrix (K × W)) :
    margM (after ρ) = kronDensity (maxMixed K) (margM ρ) := by
  apply DensityMatrix.ext
  ext ⟨p, w⟩ ⟨p', w'⟩
  simp only [margM, partialTraceLeft_apply, after_apply, kronDensity, maxMixed, kronecker_apply,
    Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
  rw [← Finset.mul_sum]

theorem before_links (ρ : DensityMatrix (K × W)) : margL (before ρ) = maxMixed K := by
  apply DensityMatrix.ext
  show partialTraceRight ((maxMixed K).mat ⊗ₖ ρ.mat) = _
  rw [partialTraceRight_kron, ρ.trace_eq_one, one_smul]

theorem before_matter (ρ : DensityMatrix (K × W)) : margM (before ρ) = ρ := by
  apply DensityMatrix.ext
  show partialTraceLeft ((maxMixed K).mat ⊗ₖ ρ.mat) = _
  rw [partialTraceLeft_kron, (maxMixed K).trace_eq_one, one_smul]

/-- **THEOREM** (step 1(a)). `ΔS_links = S(ρ_P) − ln |K|`. -/
theorem swap_deltaS_links (ρ : DensityMatrix (K × W)) :
    vonNeumannEntropy (margL (after ρ)) - vonNeumannEntropy (margL (before ρ)) =
      vonNeumannEntropy (margL ρ) - Real.log (Fintype.card K) := by
  rw [after_links, before_links, entropy_maxMixed]

/-- **THEOREM** (step 1(b)). `ΔS_matter = ln |K| + S(ρ_W) − S(ρ)`. -/
theorem swap_deltaS_matter (ρ : DensityMatrix (K × W)) :
    vonNeumannEntropy (margM (after ρ)) - vonNeumannEntropy (margM (before ρ)) =
      Real.log (Fintype.card K) + vonNeumannEntropy (margM ρ) - vonNeumannEntropy ρ := by
  rw [after_matter, before_matter, entropy_kron, entropy_maxMixed]

/-- **THEOREM** (step 1(c)). The ball's entropy is unchanged: `ln |K| + S(ρ)` before and after. -/
theorem swap_ball (ρ : DensityMatrix (K × W)) :
    vonNeumannEntropy (after ρ) = vonNeumannEntropy (before ρ) ∧
      vonNeumannEntropy (before ρ) = Real.log (Fintype.card K) + vonNeumannEntropy ρ := by
  refine ⟨vonNeumann_unitaryConj _ _, ?_⟩
  rw [before, entropy_kron, entropy_maxMixed]

/-- **THEOREM** (the balance of the swap). `ΔS_links + ΔS_matter = I(P : W)_ρ`, the mutual
information of the swapped-in subsystem with the rest of the matter before the move. It is `0`
when `ρ = ρ_P ⊗ ρ_W`. -/
theorem swap_balance (ρ : DensityMatrix (K × W)) :
    (vonNeumannEntropy (margL (after ρ)) - vonNeumannEntropy (margL (before ρ))) +
      (vonNeumannEntropy (margM (after ρ)) - vonNeumannEntropy (margM (before ρ))) =
        CutStationarity.mutualInfo ρ := by
  rw [swap_deltaS_links, swap_deltaS_matter, CutStationarity.mutualInfo]; ring

/-- **THEOREM** (`SectorIsArea` for the swap: when it holds and by how much it fails).
`ΔS_links = −ln |K| + s`, `s = S(ρ_P)`: the link sector loses the `k` links' entanglement exactly
when the swapped-in subsystem was pure, and otherwise falls short of it by `s ≥ 0`. -/
theorem swap_sectorIsArea_iff (ρ : DensityMatrix (K × W)) :
    vonNeumannEntropy (margL (after ρ)) - vonNeumannEntropy (margL (before ρ)) =
        -Real.log (Fintype.card K) ↔ vonNeumannEntropy (margL ρ) = 0 := by
  rw [swap_deltaS_links]; constructor <;> intro h <;> linarith

/-- `k` link ends of `|S|` levels each: `ln |S^k| = k ln |S| = k E`. -/
theorem log_card_links (S : Type*) [Fintype S] (k : ℕ) :
    Real.log (Fintype.card (Fin k → S)) = k * Real.log (Fintype.card S) := by
  rw [Fintype.card_fun, Fintype.card_fin, Nat.cast_pow, Real.log_pow]

/-- **THEOREM** (step 1, stated for `k` links of entanglement `E = ln |S|`). Swapping `k` maximally
mixed link ends with a matter subsystem `P ≅ S^k`: `ΔS_links = −kE + S(ρ_P)`,
`ΔS_matter = kE + S(ρ_W) − S(ρ)`, ball entropy unchanged. -/
theorem swap_k_links (S : Type*) [Fintype S] [DecidableEq S] [Nonempty S] (k : ℕ)
    (ρ : DensityMatrix ((Fin k → S) × W)) :
    vonNeumannEntropy (margL (after ρ)) - vonNeumannEntropy (margL (before ρ)) =
        -(k * Real.log (Fintype.card S)) + vonNeumannEntropy (margL ρ) ∧
      vonNeumannEntropy (margM (after ρ)) - vonNeumannEntropy (margM (before ρ)) =
        k * Real.log (Fintype.card S) + vonNeumannEntropy (margM ρ) - vonNeumannEntropy ρ ∧
      vonNeumannEntropy (after ρ) = vonNeumannEntropy (before ρ) := by
  refine ⟨?_, ?_, (swap_ball ρ).1⟩
  · rw [swap_deltaS_links, log_card_links]; ring
  · rw [swap_deltaS_matter, log_card_links]

/-- **THEOREM** (spectator links). Links the move does not touch (`R`, maximally mixed) add `ln |R|`
to the link sector before and after, and drop out of `ΔS_links`. -/
theorem spectator_links {R : Type*} [Fintype R] [DecidableEq R] [Nonempty R]
    (σ τ : DensityMatrix K) :
    vonNeumannEntropy (kronDensity (maxMixed R) σ) - vonNeumannEntropy (kronDensity (maxMixed R) τ) =
      vonNeumannEntropy σ - vonNeumannEntropy τ := by
  rw [entropy_kron, entropy_kron]; ring

end Swap

/-! ### Which outside partners are entangled with what (step 1(d)) -/

section Outside

variable {K O : Type*} [Fintype K] [DecidableEq K] [Nonempty K] [Fintype O] [DecidableEq O]

/-- The state of `(end, O)` in a state of `end × (P × O)`: trace out the matter subsystem `P`. -/
def traceMid (X : Matrix (K × (K × O)) (K × (K × O)) ℂ) : Matrix (K × O) (K × O) ℂ :=
  Matrix.of fun x y => ∑ p, X (x.1, (p, x.2)) (y.1, (p, y.2))

/-- Before the swap: the ball's end `K` shares the state `Φ` with its outside partners `O` (for a
cut link, `Φ` is the pure maximally entangled pair), and the matter subsystem `P` is in `ρ_P`.
Indices `(end, (P, O))`. -/
def outsideBefore (ρP : DensityMatrix K) (Φ : DensityMatrix (K × O)) :
    DensityMatrix (K × (K × O)) :=
  unitaryConjDensity swapU_unitary (kronDensity ρP Φ)

/-- After the swap of the end with `P` (a unitary inside the ball; `O` untouched). -/
def outsideAfter (ρP : DensityMatrix K) (Φ : DensityMatrix (K × O)) :
    DensityMatrix (K × (K × O)) :=
  unitaryConjDensity swapU_unitary (outsideBefore ρP Φ)

theorem outsideAfter_mat (ρP : DensityMatrix K) (Φ : DensityMatrix (K × O)) :
    (outsideAfter ρP Φ).mat = ρP.mat ⊗ₖ Φ.mat := by
  show swapU K O * (swapU K O * (ρP.mat ⊗ₖ Φ.mat) * (swapU K O)ᴴ) * (swapU K O)ᴴ = _
  rw [swapU_conj, swapU_conj, Matrix.submatrix_submatrix]
  ext i j; rfl

theorem outsideBefore_apply (ρP : DensityMatrix K) (Φ : DensityMatrix (K × O)) (a a' p p' : K)
    (o o' : O) :
    (outsideBefore ρP Φ).mat (a, (p, o)) (a', (p', o')) = ρP.mat p p' * Φ.mat (a, o) (a', o') := by
  show (swapU K O * (ρP.mat ⊗ₖ Φ.mat) * (swapU K O)ᴴ) _ _ = _
  rw [swapU_conj]; rfl

/-- **THEOREM** (step 1(d), before). The end and the outside share `Φ`; the matter subsystem and the
outside are uncorrelated, `ρ_P ⊗ Φ_O`. -/
theorem outsideBefore_marginals (ρP : DensityMatrix K) (Φ : DensityMatrix (K × O)) :
    traceMid (outsideBefore ρP Φ).mat = Φ.mat ∧
      partialTraceLeft (outsideBefore ρP Φ).mat = ρP.mat ⊗ₖ partialTraceLeft Φ.mat := by
  constructor
  · ext ⟨a, o⟩ ⟨a', o'⟩
    simp only [traceMid, Matrix.of_apply, outsideBefore_apply, ← Finset.sum_mul]
    have := ρP.trace_eq_one
    rw [Matrix.trace] at this
    simp only [Matrix.diag] at this
    rw [this, one_mul]
  · ext ⟨p, o⟩ ⟨p', o'⟩
    simp only [partialTraceLeft_apply, outsideBefore_apply,
      kronecker_apply, ← Finset.mul_sum]

/-- **THEOREM** (step 1(d), after). The outside partners now share `Φ` with the matter subsystem `P`
exactly as they shared it with the end, and the end holds `ρ_P`, uncorrelated with the outside:
`(end, O)` is `ρ_P ⊗ Φ_O`. The boundary still cuts the same entanglement; matter carries it. -/
theorem outsideAfter_marginals (ρP : DensityMatrix K) (Φ : DensityMatrix (K × O)) :
    partialTraceLeft (outsideAfter ρP Φ).mat = Φ.mat ∧
      traceMid (outsideAfter ρP Φ).mat = ρP.mat ⊗ₖ partialTraceLeft Φ.mat := by
  rw [outsideAfter_mat, partialTraceLeft_kron, ρP.trace_eq_one, one_smul]
  refine ⟨rfl, ?_⟩
  ext ⟨a, o⟩ ⟨a', o'⟩
  simp only [traceMid, Matrix.of_apply, kronecker_apply, partialTraceLeft_apply,
    ← Finset.mul_sum]

end Outside

/-! ## §4a. Subadditivity for faithful marginals: `I = D(ρ ‖ ρ_A ⊗ ρ_B) ≥ 0` -/

section Subadditivity

variable {A B : Type*} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]

/-- **THEOREM**. For faithful `ρ_A`, `ρ_B`: `ln(ρ_A ⊗ ρ_B) = ln ρ_A ⊗ 1 + 1 ⊗ ln ρ_B`. -/
theorem matrixLog_kron {ρA : DensityMatrix A} {ρB : DensityMatrix B} (hA : Faithful ρA)
    (hB : Faithful ρB) :
    matrixLog (kronDensity ρA ρB).isHermitian =
      matrixLog ρA.isHermitian ⊗ₖ (1 : Matrix B B ℂ) +
        (1 : Matrix A A ℂ) ⊗ₖ matrixLog ρB.isHermitian := by
  set W := eb ρA ⊗ₖ eb ρB
  have hsW : star W = star (eb ρA) ⊗ₖ star (eb ρB) := by
    simp only [W, star_eq_conjTranspose, conjTranspose_kronecker]
  have hW : star W * W = 1 := by
    rw [hsW, ← mul_kronecker_mul, eb_star_mul, eb_star_mul, one_kronecker_one]
  have hW' : W * star W = 1 := by
    rw [hsW, ← mul_kronecker_mul, eb_mul_star, eb_mul_star, one_kronecker_one]
  set d : A × B → ℝ := fun x => ew ρA x.1 * ew ρB x.2
  have hdk : ∀ f g : ℝ → ℝ, diagonal (fun x : A × B => ((f (ew ρA x.1) * g (ew ρB x.2) : ℝ) : ℂ)) =
      diagonal (fun i => ((f (ew ρA i) : ℝ) : ℂ)) ⊗ₖ diagonal (fun j => ((g (ew ρB j) : ℝ) : ℂ)) := by
    intro f g
    rw [diagonal_kronecker_diagonal]; congr 1; funext x; push_cast; rfl
  have hmat : (kronDensity ρA ρB).mat = W * diagonal (fun x => ((d x : ℝ) : ℂ)) * star W := by
    have e1 : ρA.mat = eb ρA * diagonal (fun i => ((ew ρA i : ℝ) : ℂ)) * star (eb ρA) :=
      mat_eq_spec ρA
    have e2 : ρB.mat = eb ρB * diagonal (fun i => ((ew ρB i : ℝ) : ℂ)) * star (eb ρB) :=
      mat_eq_spec ρB
    show ρA.mat ⊗ₖ ρB.mat = _
    rw [e1, e2, show (fun x : A × B => ((d x : ℝ) : ℂ)) =
      (fun x : A × B => ((id (ew ρA x.1) * id (ew ρB x.2) : ℝ) : ℂ)) from rfl, hdk, hsW,
      ← mul_kronecker_mul, ← mul_kronecker_mul]
    rfl
  have hlog : (fun x : A × B => ((Real.log (d x) : ℝ) : ℂ)) =
      fun x => ((Real.log (ew ρA x.1) * 1 : ℝ) : ℂ) + ((1 * Real.log (ew ρB x.2) : ℝ) : ℂ) := by
    funext x
    simp only [d, mul_one, one_mul]
    rw [Real.log_mul (hA.ew_pos x.1).ne' (hB.ew_pos x.2).ne']
    push_cast; ring
  rw [matrixLog, spectralMap_eq_of_conj _ hW hW' d hmat, hlog, ← diagonal_add,
    hdk (fun x => Real.log x) (fun _ => 1), hdk (fun _ => 1) (fun x => Real.log x)]
  simp only [Complex.ofReal_one, diagonal_one]
  rw [Matrix.mul_add, Matrix.add_mul, hsW, ← mul_kronecker_mul, ← mul_kronecker_mul,
    ← mul_kronecker_mul, ← mul_kronecker_mul]
  simp only [Matrix.mul_one, eb_mul_star]
  rfl

theorem trace_mul_kron_one (σ : Matrix (A × B) (A × B) ℂ) (X : Matrix A A ℂ) :
    (σ * (X ⊗ₖ (1 : Matrix B B ℂ))).trace = (partialTraceRight σ * X).trace := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, kronecker_apply, Matrix.one_apply,
    Fintype.sum_prod_type, partialTraceRight_apply, Finset.sum_mul]
  simp
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm

theorem trace_mul_one_kron (σ : Matrix (A × B) (A × B) ℂ) (Y : Matrix B B ℂ) :
    (σ * ((1 : Matrix A A ℂ) ⊗ₖ Y)).trace = (partialTraceLeft σ * Y).trace := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, kronecker_apply, Matrix.one_apply,
    Fintype.sum_prod_type, partialTraceLeft_apply, Finset.sum_mul]
  simp
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm

/-- **THEOREM**. The modular energy of a product's generator depends only on the marginals:
`⟨K_{ρ_A ⊗ ρ_B}⟩_σ = ⟨K_{ρ_A}⟩_{σ_A} + ⟨K_{ρ_B}⟩_{σ_B}`. -/
theorem modEnergy_kron {ρA : DensityMatrix A} {ρB : DensityMatrix B} (hA : Faithful ρA)
    (hB : Faithful ρB) (σ : DensityMatrix (A × B)) :
    modEnergy (kronDensity ρA ρB) σ = modEnergy ρA (margL σ) + modEnergy ρB (margM σ) := by
  simp only [modEnergy, modHam, matrixLog_kron hA hB, Matrix.mul_neg, Matrix.trace_neg,
    Complex.neg_re, Matrix.mul_add, Matrix.trace_add, Complex.add_re, trace_mul_kron_one,
    trace_mul_one_kron, neg_add]
  rfl

/-- **THEOREM** (subadditivity, as a relative entropy; formalisation of the standard fact). If the
marginals of `σ` are faithful, `I(σ) = D(σ ‖ σ_A ⊗ σ_B) ≥ 0`. -/
theorem mutualInfo_eq_relEnt (σ : DensityMatrix (A × B)) (hA : Faithful (margL σ))
    (hB : Faithful (margM σ)) :
    CutStationarity.mutualInfo σ = quantumRelEnt σ (kronDensity (margL σ) (margM σ)) := by
  rw [relEnt_eq, modEnergy_kron hA hB, ← entropy_eq_modEnergy, ← entropy_eq_modEnergy,
    CutStationarity.mutualInfo]

theorem mutualInfo_nonneg (σ : DensityMatrix (A × B)) (hA : Faithful (margL σ))
    (hB : Faithful (margM σ)) : 0 ≤ CutStationarity.mutualInfo σ := by
  rw [mutualInfo_eq_relEnt σ hA hB]
  exact relEnt_nonneg (ρ := kronDensity (margL σ) (margM σ)) (PosDef.kronecker hA hB) σ

end Subadditivity

/-! ## §3–§4. A general reversible change of the ball: `k_eff`, and the mutual-information term -/

section Ball

open Unification.EntanglementEquilibrium
open Unification.Jacobson (minkowskiMatrix)
open Unification.RegistrationCore.UnboundedModes

variable {A ι : Type*} [Fintype A] [DecidableEq A] [Fintype ι] [DecidableEq ι]

theorem margL_kronDensity (ρL : DensityMatrix A) (ρM : DensityMatrix ι) :
    margL (kronDensity ρL ρM) = ρL := DensityMatrix.ext (by
  show partialTraceRight (ρL.mat ⊗ₖ ρM.mat) = ρL.mat
  rw [partialTraceRight_kron, ρM.trace_eq_one, one_smul])

theorem margM_kronDensity (ρL : DensityMatrix A) (ρM : DensityMatrix ι) :
    margM (kronDensity ρL ρM) = ρM := DensityMatrix.ext (by
  show partialTraceLeft (ρL.mat ⊗ₖ ρM.mat) = ρM.mat
  rw [partialTraceLeft_kron, ρL.trace_eq_one, one_smul])

/-- A ball whose link and matter sectors start in a product, the link sector maximally mixed, and
which in each rest frame undergoes a reversible change `U_u` of the ball ending in **any** joint state
`σ_u` (product or correlated). AH's `WholeLinkBall` is the case where `σ_u` is a product and carries
an integer link gain; here there is no link gain: the link loss is read off the state. -/
structure SectorBall (d : ℕ) (A ι : Type*) [Fintype A] [DecidableEq A] [Nonempty A]
    [Fintype ι] [DecidableEq ι] where
  einstein : Matrix (Fin d) (Fin d) ℝ
  stress : Matrix (Fin d) (Fin d) ℝ
  einstein_symm : einstein.IsSymm
  stress_symm : stress.IsSymm
  ħ : ℝ
  ħ_pos : 0 < ħ
  ℓ : ℝ
  ℓ_pos : 0 < ℓ
  referenceCurvature : ℝ
  X : ℝ
  E : ℝ
  E_pos : 0 < E
  a : ℝ
  a_pos : 0 < a
  ρL : DensityMatrix A
  cL : ℝ
  ρL_scalar : ρL.mat = (cL : ℂ) • (1 : Matrix A A ℂ)
  ρ : DensityMatrix ι
  faithful : Faithful ρ
  modular : ModularIsBoost ρ
  modular_ħ : modular.ħ = ħ
  σJ : (Fin d → ℝ) → DensityMatrix (A × ι)
  U : (Fin d → ℝ) → Matrix (A × ι) (A × ι) ℂ
  U_unitary : ∀ u, (U u)ᴴ * U u = 1
  joint : ∀ u, (σJ u).mat = U u * (ρL.mat ⊗ₖ ρ.mat) * (U u)ᴴ

namespace SectorBall

variable {d : ℕ} [Nonempty A] (B : SectorBall d A ι)

/-- The link sector's entropy change (the state reading). -/
def deltaS_links (u : Fin d → ℝ) : ℝ := vonNeumannEntropy (margL (B.σJ u)) - vonNeumannEntropy B.ρL

/-- The matter sector's entropy change. -/
def deltaS_matter (u : Fin d → ℝ) : ℝ := vonNeumannEntropy (margM (B.σJ u)) - vonNeumannEntropy B.ρ

/-- The mutual information of the two sectors at the end of the change. -/
def corr (u : Fin d → ℝ) : ℝ := CutStationarity.mutualInfo (B.σJ u)

/-- The boost charge moved into the matter. -/
def deltaK (u : Fin d → ℝ) : ℝ := boostCharge B.modular (margM (B.σJ u)) - boostCharge B.modular B.ρ

/-- The relative entropy of the matter's new state from its old. -/
def remainder (u : Fin d → ℝ) : ℝ := quantumRelEnt (margM (B.σJ u)) B.ρ

/-- **The effective link loss** `k_eff = −ΔS_links / E`: the link sector's entropy loss counted in
links. A real number, not an integer. -/
def kEff (u : Fin d → ℝ) : ℝ := -B.deltaS_links u / B.E

/-- `η = E/a`. -/
def η : ℝ := B.E / B.a

/-- `(G_ab + λ g_ab) u^a u^b`. -/
abbrev curvQuad (u : Fin d → ℝ) : ℝ :=
  u ⬝ᵥ ((B.einstein + B.referenceCurvature • minkowskiMatrix d) *ᵥ u)

/-- **NAMED HYPOTHESIS** (`SectorDeficit τ`, the reduced form of `SectorIsArea` + `LinkDeficit τ`).
The geometry's fixed-volume area deficit is the area of the effective link loss, `a · k_eff`, to
within `τ`: `|a · (−k_eff) + coef · (G + λg)(u,u)| ≤ τ` in every rest frame. It is a hypothesis
about what the metric measures: the link sector's state (reading (C) of section AP). -/
def SectorDeficit (τ : ℝ) : Prop :=
  ∀ u, IsRestFrame u → |B.a * -B.kEff u + areaDeficitCoefficient d B.ℓ * B.curvQuad u| ≤ τ

/-- **NAMED HYPOTHESIS** (`BallModularEnergy`, finite form, as in AH). -/
def BallModularEnergy : Prop :=
  ∀ u, IsRestFrame u →
    B.deltaK u = areaDeficitCoefficient d B.ℓ * (u ⬝ᵥ (B.stress *ᵥ u) + B.X)

/-- **THEOREM** (reading (B): the boundary's entanglement never moves). The ball's entropy, which is
the entanglement the boundary cuts when the whole is pure, is the same in every rest frame. -/
theorem ball_entropy_const (u : Fin d → ℝ) :
    vonNeumannEntropy (B.σJ u) = vonNeumannEntropy (kronDensity B.ρL B.ρ) :=
  entropy_conj (B.U_unitary u) (B.joint u)

/-- **THEOREM** (step 4: the balance with the correlation). `ΔS_links + ΔS_matter = I(σ_u)`: what the
two sectors gain together is exactly the mutual information the change leaves between them. -/
theorem balance_corr (u : Fin d → ℝ) : B.deltaS_links u + B.deltaS_matter u = B.corr u := by
  have h := sectors_balance (kronDensity B.ρL B.ρ) (B.σJ u)
  rw [margL_kronDensity, margM_kronDensity, mutualInfo_kron, B.ball_entropy_const u] at h
  unfold deltaS_links deltaS_matter corr; linarith

/-- **THEOREM** (the exact first law of the matter). `ΔS_matter = (2π/ħ) Δ⟨B⟩ − D`. -/
theorem matter_first_law (u : Fin d → ℝ) :
    B.deltaS_matter u = 2 * Real.pi / B.ħ * B.deltaK u - B.remainder u := by
  rw [deltaS_matter, first_law, modEnergy_change B.modular, B.modular_ħ]
  rfl

/-- **THEOREM** (steps 3–4: the link equation with no hypothesis).
`E · k_eff = (2π/ħ) Δ⟨B⟩ − D(σ_u ‖ ρ) − I(σ_u)`. -/
theorem kEff_equation (u : Fin d → ℝ) :
    B.E * B.kEff u = 2 * Real.pi / B.ħ * B.deltaK u - B.remainder u - B.corr u := by
  have h1 := B.balance_corr u
  have h2 := B.matter_first_law u
  have : B.E * B.kEff u = -B.deltaS_links u := by
    rw [kEff]; field_simp [B.E_pos.ne']
  rw [this]; linarith

/-- **THEOREM** (the sign of the correlation). If the end state's marginals are faithful, `I ≥ 0`
(`mutualInfo_nonneg`). -/
theorem corr_nonneg {u : Fin d → ℝ} (hL : Faithful (margL (B.σJ u)))
    (hM : Faithful (margM (B.σJ u))) : 0 ≤ B.corr u :=
  mutualInfo_nonneg _ hL hM

theorem remainder_nonneg (u : Fin d → ℝ) : 0 ≤ B.remainder u := relEnt_nonneg B.faithful _

theorem eightPiG : 8 * Real.pi * Unification.Jacobson.newtonG B.ħ B.η =
    2 * Real.pi * B.a / (B.ħ * B.E) := by
  simp only [Unification.Jacobson.newtonG, η]
  field_simp [B.a_pos.ne', B.E_pos.ne', B.ħ_pos.ne']
  ring

/-- **THEOREM** (the time–time equation as an identity). With `BallModularEnergy`, in every rest
frame, `coef · ((G + λg)(u,u) − 8πG q) = [a·(−k_eff) + coef·(G + λg)(u,u)] − (a/E)(D + I)`,
`q = T(u,u) + X`, `G = a/(4ħE)`. The bracket is what `SectorDeficit` bounds. -/
theorem einstein_identity (hK : B.BallModularEnergy) {u : Fin d → ℝ} (hu : IsRestFrame u) :
    areaDeficitCoefficient d B.ℓ * (B.curvQuad u - 8 * Real.pi *
        Unification.Jacobson.newtonG B.ħ B.η * (u ⬝ᵥ (B.stress *ᵥ u) + B.X)) =
      (B.a * -B.kEff u + areaDeficitCoefficient d B.ℓ * B.curvQuad u) -
        B.a / B.E * (B.remainder u + B.corr u) := by
  have hw := B.kEff_equation u
  rw [hK u hu] at hw
  rw [B.eightPiG]
  have hE := B.E_pos
  have hħ := B.ħ_pos
  have hk : B.kEff u = (2 * Real.pi / B.ħ * (areaDeficitCoefficient d B.ℓ *
      (u ⬝ᵥ (B.stress *ᵥ u) + B.X)) - B.remainder u - B.corr u) / B.E := by
    rw [eq_div_iff hE.ne']; linarith
  rw [hk]
  field_simp
  ring

/-- **THEOREM** (Einstein's time–time equation with both remainders). Under `SectorDeficit τ` and
`BallModularEnergy`: `|(G + λg)(u,u) − 8πG(T(u,u) + X)| ≤ (τ + (a/E)|D + I|)/coef`. -/
theorem einstein_remainder (hd : 2 ≤ d) {τ : ℝ} (hS : B.SectorDeficit τ)
    (hK : B.BallModularEnergy) {u : Fin d → ℝ} (hu : IsRestFrame u) :
    |B.curvQuad u - 8 * Real.pi * Unification.Jacobson.newtonG B.ħ B.η *
        (u ⬝ᵥ (B.stress *ᵥ u) + B.X)| ≤
      (τ + B.a / B.E * |B.remainder u + B.corr u|) / areaDeficitCoefficient d B.ℓ := by
  have hc := areaDeficitCoefficient_pos hd B.ℓ_pos
  have hid := B.einstein_identity hK hu
  have hs := hS u hu
  have hae : 0 < B.a / B.E := div_pos B.a_pos B.E_pos
  rw [le_div_iff₀ hc, mul_comm, ← abs_of_pos hc, ← abs_mul, hid]
  calc |B.a * -B.kEff u + areaDeficitCoefficient d B.ℓ * B.curvQuad u -
        B.a / B.E * (B.remainder u + B.corr u)|
      ≤ |B.a * -B.kEff u + areaDeficitCoefficient d B.ℓ * B.curvQuad u| +
        |B.a / B.E * (B.remainder u + B.corr u)| := abs_sub _ _
    _ ≤ τ + B.a / B.E * |B.remainder u + B.corr u| := by
        rw [abs_mul, abs_of_pos hae]; linarith

/-- **THEOREM** (the sign: the remainder is one-sided). Under `SectorDeficit τ` and
`BallModularEnergy`, if `I ≥ 0`: `−τ − (a/E)(D + I) ≤ coef · ((G + λg)(u,u) − 8πG q) ≤ τ`. The
curvature can fall short of what the matter's charge asks by `D + I`, never exceed it (beyond `τ`):
both the relative entropy and the correlation are modular energy the matter took without taking
link entanglement. -/
theorem einstein_signed {τ : ℝ} (hS : B.SectorDeficit τ)
    (hK : B.BallModularEnergy) {u : Fin d → ℝ} (hu : IsRestFrame u) (hI : 0 ≤ B.corr u) :
    -τ - B.a / B.E * (B.remainder u + B.corr u) ≤
        areaDeficitCoefficient d B.ℓ * (B.curvQuad u - 8 * Real.pi *
          Unification.Jacobson.newtonG B.ħ B.η * (u ⬝ᵥ (B.stress *ᵥ u) + B.X)) ∧
      areaDeficitCoefficient d B.ℓ * (B.curvQuad u - 8 * Real.pi *
          Unification.Jacobson.newtonG B.ħ B.η * (u ⬝ᵥ (B.stress *ᵥ u) + B.X)) ≤ τ := by
  rw [B.einstein_identity hK hu]
  have hs := abs_le.mp (hS u hu)
  have hae : 0 < B.a / B.E := div_pos B.a_pos B.E_pos
  have hn : 0 ≤ B.a / B.E * (B.remainder u + B.corr u) :=
    mul_nonneg hae.le (add_nonneg (B.remainder_nonneg u) hI)
  constructor <;> linarith [hs.1, hs.2]

/-- **THEOREM** (relative form, no whole-link rounding). Under `SectorDeficit τ` and
`BallModularEnergy`, if `|D + I| ≤ r |Q|` with `Q = (2π/ħ) Δ⟨B⟩` the modular energy moved:
`|(G + λg)(u,u) − 8πG q| ≤ τ/coef + r · 8πG |q|`. With `τ = 0` there is no `E/Q` term: nothing
requires a whole link to move. -/
theorem einstein_relative (hd : 2 ≤ d) {τ r : ℝ} (hS : B.SectorDeficit τ)
    (hK : B.BallModularEnergy) {u : Fin d → ℝ} (hu : IsRestFrame u)
    (hr : |B.remainder u + B.corr u| ≤ r * |2 * Real.pi / B.ħ * B.deltaK u|) :
    |B.curvQuad u - 8 * Real.pi * Unification.Jacobson.newtonG B.ħ B.η *
        (u ⬝ᵥ (B.stress *ᵥ u) + B.X)| ≤
      τ / areaDeficitCoefficient d B.ℓ + r * (8 * Real.pi * Unification.Jacobson.newtonG B.ħ B.η *
        |u ⬝ᵥ (B.stress *ᵥ u) + B.X|) := by
  have hc := areaDeficitCoefficient_pos hd B.ℓ_pos
  have h := B.einstein_remainder hd hS hK hu
  have hae : 0 < B.a / B.E := div_pos B.a_pos B.E_pos
  have hħ := B.ħ_pos
  have hE := B.E_pos
  set q := u ⬝ᵥ (B.stress *ᵥ u) + B.X
  have hQ : |2 * Real.pi / B.ħ * B.deltaK u| =
      2 * Real.pi / B.ħ * areaDeficitCoefficient d B.ℓ * |q| := by
    rw [hK u hu, ← mul_assoc, abs_mul, abs_of_pos (by positivity)]
  have key : B.a / B.E * |B.remainder u + B.corr u| / areaDeficitCoefficient d B.ℓ ≤
      r * (8 * Real.pi * Unification.Jacobson.newtonG B.ħ B.η * |q|) := by
    rw [B.eightPiG, div_le_iff₀ hc]
    calc B.a / B.E * |B.remainder u + B.corr u|
        ≤ B.a / B.E * (r * |2 * Real.pi / B.ħ * B.deltaK u|) :=
          mul_le_mul_of_nonneg_left hr hae.le
      _ = r * (2 * Real.pi * B.a / (B.ħ * B.E) * |q|) * areaDeficitCoefficient d B.ℓ := by
          rw [hQ]; field_simp
  calc _ ≤ (τ + B.a / B.E * |B.remainder u + B.corr u|) / areaDeficitCoefficient d B.ℓ := h
    _ = τ / areaDeficitCoefficient d B.ℓ +
        B.a / B.E * |B.remainder u + B.corr u| / areaDeficitCoefficient d B.ℓ := add_div _ _ _
    _ ≤ _ := by linarith

theorem curvQuad_symm : (B.einstein + B.referenceCurvature • minkowskiMatrix d).IsSymm := by
  rw [Matrix.IsSymm, Matrix.transpose_add, Matrix.transpose_smul, B.einstein_symm.eq,
    (Unification.Jacobson.minkowskiMatrix_isSymm d).eq]

/-- **THEOREM** (reading (B) gives no gravity). If the geometry's deficit tracked the boundary's
total entanglement, `(a/E) ΔS_ball`, to within `τ` in every rest frame, then `G_ab + λ g_ab ∝ g_ab`
whatever the matter does: the ball's entanglement with the outside never moves under a reversible
change inside it (`ball_entropy_const`). -/
theorem readingB_no_gravity (hd : 2 ≤ d) {τ : ℝ}
    (hB : ∀ u, IsRestFrame u → |B.a / B.E * (vonNeumannEntropy (B.σJ u) -
      vonNeumannEntropy (kronDensity B.ρL B.ρ)) + areaDeficitCoefficient d B.ℓ * B.curvQuad u| ≤ τ) :
    ∃ c : ℝ, B.einstein + B.referenceCurvature • minkowskiMatrix d = c • minkowskiMatrix d := by
  have hc := areaDeficitCoefficient_pos hd B.ℓ_pos
  refine ⟨_, CutEquilibrium.symm_eq_smul_of_restFrame_bounded hd _ B.curvQuad_symm
    (τ / areaDeficitCoefficient d B.ℓ) fun u hu => ?_⟩
  have h := hB u hu
  rw [B.ball_entropy_const u, sub_self, mul_zero, zero_add, abs_mul, abs_of_pos hc] at h
  rw [le_div_iff₀ hc, mul_comm]; exact h

/-- **THEOREM** (the field equation when `D + I` is bounded over all rest frames). Under
`SectorDeficit τ` and `BallModularEnergy`, if `|D + I| ≤ M` in every rest frame:
`G_ab + Λ g_ab = 8πG T_ab` exactly, `|Λ − (λ + 8πG X)| ≤ (τ + (a/E) M)/coef`. -/
theorem einstein_of_uniform (hd : 2 ≤ d) {τ : ℝ} (hS : B.SectorDeficit τ)
    (hK : B.BallModularEnergy) {M : ℝ}
    (hR : ∀ u, IsRestFrame u → |B.remainder u + B.corr u| ≤ M) :
    ∃ Λ : ℝ, B.einstein + Λ • minkowskiMatrix d =
        (8 * Real.pi * Unification.Jacobson.newtonG B.ħ B.η) • B.stress ∧
      |Λ - (B.referenceCurvature + 8 * Real.pi * Unification.Jacobson.newtonG B.ħ B.η * B.X)| ≤
        (τ + B.a / B.E * M) / areaDeficitCoefficient d B.ℓ := by
  set α := 8 * Real.pi * Unification.Jacobson.newtonG B.ħ B.η
  set coef := areaDeficitCoefficient d B.ℓ
  have hc : 0 < coef := areaDeficitCoefficient_pos hd B.ℓ_pos
  set r := (τ + B.a / B.E * M) / coef
  set Nm := B.einstein + B.referenceCurvature • minkowskiMatrix d - α • B.stress with hN
  have hNs : Nm.IsSymm := by
    rw [hN, Matrix.IsSymm, Matrix.transpose_sub, Matrix.transpose_smul, B.curvQuad_symm.eq,
      B.stress_symm.eq]
  have hNq : ∀ u, u ⬝ᵥ (Nm *ᵥ u) = B.curvQuad u - α * (u ⬝ᵥ (B.stress *ᵥ u)) := by
    intro u
    rw [hN, Matrix.sub_mulVec, Matrix.smul_mulVec, dotProduct_sub, dotProduct_smul, smul_eq_mul]
  have hfr : ∀ u, IsRestFrame u → |u ⬝ᵥ (Nm *ᵥ u) - α * B.X| ≤ r := by
    intro u hu
    have h := B.einstein_remainder hd hS hK hu
    rw [hNq]
    have hmono : (τ + B.a / B.E * |B.remainder u + B.corr u|) / coef ≤ r := by
      refine div_le_div_of_nonneg_right ?_ hc.le
      have := mul_le_mul_of_nonneg_left (hR u hu) (div_pos B.a_pos B.E_pos).le
      linarith
    calc |B.curvQuad u - α * (u ⬝ᵥ (B.stress *ᵥ u)) - α * B.X|
        = |B.curvQuad u - α * (u ⬝ᵥ (B.stress *ᵥ u) + B.X)| := by ring_nf
      _ ≤ _ := h
      _ ≤ r := hmono
  have hNb := CutEquilibrium.symm_eq_smul_of_restFrame_bounded hd Nm hNs (r + |α * B.X|)
    fun u hu => by
      have h := hfr u hu
      calc |u ⬝ᵥ (Nm *ᵥ u)| = |(u ⬝ᵥ (Nm *ᵥ u) - α * B.X) + α * B.X| := by ring_nf
        _ ≤ |u ⬝ᵥ (Nm *ᵥ u) - α * B.X| + |α * B.X| := abs_add_le _ _
        _ ≤ r + |α * B.X| := by linarith
  set c := Nm ⟨0, by omega⟩ ⟨0, by omega⟩
  refine ⟨B.referenceCurvature + c, ?_, ?_⟩
  · have h1 : B.einstein + B.referenceCurvature • minkowskiMatrix d - α • B.stress =
        (-c) • minkowskiMatrix d := hNb
    rw [add_smul, ← add_assoc]
    rw [sub_eq_iff_eq_add] at h1
    rw [h1, neg_smul]
    abel
  · have h := hfr _ (isRestFrame_time hd)
    rw [Unification.Jacobson.basisVec_dotProduct_mulVec] at h
    have e : B.referenceCurvature + c - (B.referenceCurvature + α * B.X) =
        Nm ⟨0, by omega⟩ ⟨0, by omega⟩ - α * B.X := by ring
    rw [e]
    exact h

/-- **THEOREM** (the time–time equation from any link-loss count). If a number `k` of links lost
satisfies `E k = Q − R` (`Q = (2π/ħ) Δ⟨B⟩`) and the geometry's deficit is `a k` to within `τ`, then
with `BallModularEnergy`: `|(G + λg)(u,u) − 8πG q| ≤ (τ + (a/E)|R|)/coef`. -/
theorem einstein_of_loss (hd : 2 ≤ d) (hK : B.BallModularEnergy) {u : Fin d → ℝ}
    (hu : IsRestFrame u) {k R τ : ℝ} (hk : B.E * k = 2 * Real.pi / B.ħ * B.deltaK u - R)
    (hS : |B.a * -k + areaDeficitCoefficient d B.ℓ * B.curvQuad u| ≤ τ) :
    |B.curvQuad u - 8 * Real.pi * Unification.Jacobson.newtonG B.ħ B.η *
        (u ⬝ᵥ (B.stress *ᵥ u) + B.X)| ≤
      (τ + B.a / B.E * |R|) / areaDeficitCoefficient d B.ℓ := by
  have hc := areaDeficitCoefficient_pos hd B.ℓ_pos
  have hae : 0 < B.a / B.E := div_pos B.a_pos B.E_pos
  have hE := B.E_pos
  have hħ := B.ħ_pos
  rw [hK u hu] at hk
  have hid : areaDeficitCoefficient d B.ℓ * (B.curvQuad u - 8 * Real.pi *
        Unification.Jacobson.newtonG B.ħ B.η * (u ⬝ᵥ (B.stress *ᵥ u) + B.X)) =
      (B.a * -k + areaDeficitCoefficient d B.ℓ * B.curvQuad u) - B.a / B.E * R := by
    rw [B.eightPiG]
    have hk' : k = (2 * Real.pi / B.ħ * (areaDeficitCoefficient d B.ℓ *
        (u ⬝ᵥ (B.stress *ᵥ u) + B.X)) - R) / B.E := by
      rw [eq_div_iff hE.ne']; linarith
    rw [hk']; field_simp; ring
  rw [le_div_iff₀ hc, mul_comm, ← abs_of_pos hc, ← abs_mul, hid]
  calc |B.a * -k + areaDeficitCoefficient d B.ℓ * B.curvQuad u - B.a / B.E * R|
      ≤ |B.a * -k + areaDeficitCoefficient d B.ℓ * B.curvQuad u| + |B.a / B.E * R| := abs_sub _ _
    _ ≤ τ + B.a / B.E * |R| := by rw [abs_mul, abs_of_pos hae]; linarith

/-- The cross-boundary link loss: `k_× = −(ΔS_links − I/2)/E`. For a pure whole (ball and outside),
`S_links = ½ I(links : outside) + ½ I(links : matter)` (standard identity for pure tripartite
states, not formalised here), and the reference has `I = 0`, so `E k_×` is the drop of
`½ I(links : outside)`: the entanglement the link sector shares across the cut. -/
def kCross (u : Fin d → ℝ) : ℝ := -(B.deltaS_links u - B.corr u / 2) / B.E

/-- **THEOREM** (step 4, cross-boundary count). `E k_× = (2π/ħ) Δ⟨B⟩ − D − I/2`. -/
theorem kCross_equation (u : Fin d → ℝ) :
    B.E * B.kCross u = 2 * Real.pi / B.ħ * B.deltaK u - (B.remainder u + B.corr u / 2) := by
  have h1 := B.balance_corr u
  have h2 := B.matter_first_law u
  have : B.E * B.kCross u = -(B.deltaS_links u - B.corr u / 2) := by
    rw [kCross]; field_simp [B.E_pos.ne']
  rw [this]; linarith

/-- **THEOREM** (Einstein with the cross-boundary count). If the geometry's deficit is `a k_×` to
within `τ`: `|(G + λg)(u,u) − 8πG q| ≤ (τ + (a/E)|D + I/2|)/coef`. -/
theorem einstein_cross (hd : 2 ≤ d) (hK : B.BallModularEnergy) {u : Fin d → ℝ}
    (hu : IsRestFrame u) {τ : ℝ}
    (hS : |B.a * -B.kCross u + areaDeficitCoefficient d B.ℓ * B.curvQuad u| ≤ τ) :
    |B.curvQuad u - 8 * Real.pi * Unification.Jacobson.newtonG B.ħ B.η *
        (u ⬝ᵥ (B.stress *ᵥ u) + B.X)| ≤
      (τ + B.a / B.E * |B.remainder u + B.corr u / 2|) / areaDeficitCoefficient d B.ℓ :=
  B.einstein_of_loss hd hK hu (B.kCross_equation u) hS

end SectorBall

end Ball

/-! ## §2–§3 on AH's ball: `SectorIsArea` reduced to `k_eff` -/

section WholeLink

open Unification.EntanglementEquilibrium
open Unification.Jacobson (minkowskiMatrix)
open Unification.RegistrationCore.UnboundedModes

variable {d : ℕ} {A ι : Type*} [Fintype A] [DecidableEq A] [Nonempty A] [Fintype ι] [DecidableEq ι]

namespace WholeLinkBallExt

variable (B : WholeLinkBall d A ι)

/-- AH's ball as a `SectorBall`: its end state is the product `σ_L u ⊗ σ u`. -/
def toSectorBall : SectorBall d A ι where
  einstein := B.einstein
  stress := B.stress
  einstein_symm := B.einstein_symm
  stress_symm := B.stress_symm
  ħ := B.ħ
  ħ_pos := B.ħ_pos
  ℓ := B.ℓ
  ℓ_pos := B.ℓ_pos
  referenceCurvature := B.referenceCurvature
  X := B.X
  E := B.E
  E_pos := B.E_pos
  a := B.a
  a_pos := B.a_pos
  ρL := B.ρL
  cL := B.cL
  ρL_scalar := B.ρL_scalar
  ρ := B.ρ
  faithful := B.faithful
  modular := B.modular
  modular_ħ := B.modular_ħ
  σJ u := kronDensity (B.σL u) (B.σ u)
  U := B.U
  U_unitary := B.U_unitary
  joint u := B.product u

theorem toSectorBall_deltaS_links (u : Fin d → ℝ) :
    (toSectorBall B).deltaS_links u = B.deltaS_links u := by
  simp only [SectorBall.deltaS_links, toSectorBall, margL_kronDensity]; rfl

theorem toSectorBall_corr (u : Fin d → ℝ) : (toSectorBall B).corr u = 0 :=
  mutualInfo_kron _ _

theorem toSectorBall_deltaK (u : Fin d → ℝ) : (toSectorBall B).deltaK u = B.deltaK u := by
  simp only [SectorBall.deltaK, toSectorBall, margM_kronDensity]; rfl

theorem toSectorBall_remainder (u : Fin d → ℝ) :
    (toSectorBall B).remainder u = B.remainder u := by
  simp only [SectorBall.remainder, toSectorBall, margM_kronDensity]; rfl

/-- The effective link loss of AH's ball, `k_eff = −ΔS_links/E`. -/
def kEff (u : Fin d → ℝ) : ℝ := -B.deltaS_links u / B.E

theorem toSectorBall_kEff (u : Fin d → ℝ) : (toSectorBall B).kEff u = kEff B u := by
  simp only [SectorBall.kEff, kEff, toSectorBall_deltaS_links]; rfl

/-- **THEOREM** (step 3: the whole-link equation needs no hypothesis in `k_eff`).
`E · k_eff = (2π/ħ) Δ⟨B⟩ − D(σ_u ‖ ρ)`, in every frame: `balance` and the first law. -/
theorem kEff_equation (u : Fin d → ℝ) :
    B.E * kEff B u = 2 * Real.pi / B.ħ * B.deltaK u - B.remainder u := by
  have h := (toSectorBall B).kEff_equation u
  rwa [toSectorBall_kEff, toSectorBall_deltaK, toSectorBall_remainder, toSectorBall_corr,
    sub_zero] at h

/-- **THEOREM**. `k_eff ≥ 0`: links (in the state reading) can only be lost. -/
theorem kEff_nonneg (u : Fin d → ℝ) : 0 ≤ kEff B u := by
  have h := (B.signs u).2.2
  rw [kEff]; exact div_nonneg (by linarith) B.E_pos.le

/-- **THEOREM** (what `SectorIsArea` says, exactly). `SectorIsArea` holds iff in every rest frame the
graph reading's link loss `−linkGain` equals the state reading's `k_eff`. Its content is that the
integer link count of the varied ball is the link sector's entropy loss in units of `E`. -/
theorem sectorIsArea_iff : B.SectorIsArea ↔ ∀ u, IsRestFrame u → kEff B u = -(B.linkGain u : ℝ) := by
  have hE := B.E_pos
  constructor
  · intro h u hu; rw [kEff, h u hu]; field_simp
  · intro h u hu
    have := h u hu
    rw [kEff, div_eq_iff hE.ne'] at this
    linarith

/-- `SectorDeficit τ` for AH's ball: the geometry's deficit is the area `a · k_eff` of the state
reading's link loss, to within `τ`. -/
def SectorDeficit (τ : ℝ) : Prop := (toSectorBall B).SectorDeficit τ

/-- **THEOREM** (the reduced hypothesis is implied by AH's two). `SectorIsArea` and `LinkDeficit τ`
together give `SectorDeficit τ`. -/
theorem sectorDeficit_of (hA : B.SectorIsArea) {τ : ℝ} (hD : B.LinkDeficit τ) :
    SectorDeficit B τ := by
  intro u hu
  have h := hD u hu
  rw [toSectorBall_kEff, (sectorIsArea_iff B).1 hA u hu, neg_neg]
  exact h

theorem ballModularEnergy_iff :
    (toSectorBall B).BallModularEnergy ↔ B.BallModularEnergy := by
  simp only [SectorBall.BallModularEnergy, WholeLinkBall.BallModularEnergy, toSectorBall_deltaK]
  rfl

/-- **THEOREM** (step 3: `einstein_remainder` on the reduced hypothesis). Under `SectorDeficit τ` and
`BallModularEnergy`: `|(G + λg)(u,u) − 8πG(T(u,u) + X)| ≤ (τ + (a/E) D)/coef`. AH's
`einstein_remainder` is the case `SectorIsArea` + `LinkDeficit τ` (`sectorDeficit_of`). -/
theorem einstein_remainder_eff (hd : 2 ≤ d) {τ : ℝ} (hS : SectorDeficit B τ)
    (hK : B.BallModularEnergy) {u : Fin d → ℝ} (hu : IsRestFrame u) :
    |B.curvQuad u - 8 * Real.pi * Unification.Jacobson.newtonG B.ħ B.η *
        (u ⬝ᵥ (B.stress *ᵥ u) + B.X)| ≤
      (τ + B.a / B.E * B.remainder u) / areaDeficitCoefficient d B.ℓ := by
  have h := (toSectorBall B).einstein_remainder hd hS ((ballModularEnergy_iff B).2 hK) hu
  rw [toSectorBall_remainder, toSectorBall_corr, add_zero,
    abs_of_nonneg (show 0 ≤ B.remainder u from relEnt_nonneg B.faithful _)] at h
  exact h

/-- **THEOREM** (no whole-link window). Under `SectorDeficit τ` and `BallModularEnergy`, if
`D ≤ r Q`: `|(G + λg)(u,u) − 8πG q| ≤ τ/coef + r · 8πG |q|`. Compare AL's `einstein_relative`
(`8πG q (E/Q + r)` under `SectorIsArea` and `LinkDeficit a`): the `E/Q` term was the whole-link
rounding, and it is gone; the hot side's `D ≤ rQ` (AL's `hot_side_room`) holds for every `Q`. -/
theorem einstein_relative_eff (hd : 2 ≤ d) {τ r : ℝ} (hS : SectorDeficit B τ)
    (hK : B.BallModularEnergy) {u : Fin d → ℝ} (hu : IsRestFrame u)
    (hr : B.remainder u ≤ r * |2 * Real.pi / B.ħ * B.deltaK u|) :
    |B.curvQuad u - 8 * Real.pi * Unification.Jacobson.newtonG B.ħ B.η *
        (u ⬝ᵥ (B.stress *ᵥ u) + B.X)| ≤
      τ / areaDeficitCoefficient d B.ℓ + r * (8 * Real.pi *
        Unification.Jacobson.newtonG B.ħ B.η * |u ⬝ᵥ (B.stress *ᵥ u) + B.X|) := by
  have h := (toSectorBall B).einstein_relative hd hS ((ballModularEnergy_iff B).2 hK) hu (by
    rw [toSectorBall_remainder, toSectorBall_corr, add_zero, toSectorBall_deltaK,
      abs_of_nonneg (show 0 ≤ B.remainder u from relEnt_nonneg B.faithful _)]
    exact hr)
  exact h

end WholeLinkBallExt

end WholeLink

/-! ## §4b. The half swap: a fractional link and the correlation -/

section HalfSwap

open CutStationarity.Witness

/-- **THEOREM** (AD's half swap in the state reading). The link sector loses
`k_eff = (3/4) log₂ 3 − 1 ≈ 0.19` of a link (`0 < k_eff < 1`), the matter gains
`2 − (3/4) log₂ 3 ≈ 0.81` links' worth, and the difference is the correlation
`I/E = 3 − (3/2) log₂ 3 ≈ 0.62`: `E k_eff = ΔS_matter − I`. -/
theorem half_swap_kEff :
    -(vonNeumannEntropy (margL ballMid) - vonNeumannEntropy (margL ballBefore)) / Real.log 2 =
        3 / 4 * (Real.log 3 / Real.log 2) - 1 ∧
      0 < 3 / 4 * (Real.log 3 / Real.log 2) - 1 ∧ 3 / 4 * (Real.log 3 / Real.log 2) - 1 < 1 ∧
      -(vonNeumannEntropy (margL ballMid) - vonNeumannEntropy (margL ballBefore)) =
        (vonNeumannEntropy (margM ballMid) - vonNeumannEntropy (margM ballBefore)) -
          CutStationarity.mutualInfo ballMid := by
  have h2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h16 : 4 * Real.log 2 < 3 * Real.log 3 := by
    have h : Real.log ((2 : ℝ) ^ 4) < Real.log ((3 : ℝ) ^ 3) :=
      Real.log_lt_log (by norm_num) (by norm_num)
    rw [Real.log_pow, Real.log_pow] at h; push_cast at h; linarith
  have h256 : 3 * Real.log 3 < 8 * Real.log 2 := by
    have h : Real.log ((3 : ℝ) ^ 3) < Real.log ((2 : ℝ) ^ 8) :=
      Real.log_lt_log (by norm_num) (by norm_num)
    rw [Real.log_pow, Real.log_pow] at h; push_cast at h; linarith
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [S_mid_L, S_before_L]; field_simp; ring
  · have : 4 / 3 < Real.log 3 / Real.log 2 := by rw [lt_div_iff₀ h2]; linarith
    linarith
  · have : Real.log 3 / Real.log 2 < 8 / 3 := by rw [div_lt_iff₀ h2]; linarith
    linarith
  · rw [CutStationarity.mutualInfo, S_mid]
    rw [S_mid_L, S_before_L, S_mid_M, S_before_M]; ring

end HalfSwap

end

end Unification.RegistrationCore.SectorArea

#print axioms Unification.RegistrationCore.SectorArea.maxMixed
#print axioms Unification.RegistrationCore.SectorArea.entropy_maxMixed
#print axioms Unification.RegistrationCore.SectorArea.swapEquiv
#print axioms Unification.RegistrationCore.SectorArea.swapU
#print axioms Unification.RegistrationCore.SectorArea.swapU_conj
#print axioms Unification.RegistrationCore.SectorArea.swapU_unitary
#print axioms Unification.RegistrationCore.SectorArea.swapEquiv_involutive
#print axioms Unification.RegistrationCore.SectorArea.before
#print axioms Unification.RegistrationCore.SectorArea.after
#print axioms Unification.RegistrationCore.SectorArea.after_mat
#print axioms Unification.RegistrationCore.SectorArea.after_apply
#print axioms Unification.RegistrationCore.SectorArea.card_inv_mul
#print axioms Unification.RegistrationCore.SectorArea.after_links
#print axioms Unification.RegistrationCore.SectorArea.after_matter
#print axioms Unification.RegistrationCore.SectorArea.before_links
#print axioms Unification.RegistrationCore.SectorArea.before_matter
#print axioms Unification.RegistrationCore.SectorArea.swap_deltaS_links
#print axioms Unification.RegistrationCore.SectorArea.swap_deltaS_matter
#print axioms Unification.RegistrationCore.SectorArea.swap_ball
#print axioms Unification.RegistrationCore.SectorArea.swap_balance
#print axioms Unification.RegistrationCore.SectorArea.swap_sectorIsArea_iff
#print axioms Unification.RegistrationCore.SectorArea.log_card_links
#print axioms Unification.RegistrationCore.SectorArea.swap_k_links
#print axioms Unification.RegistrationCore.SectorArea.spectator_links
#print axioms Unification.RegistrationCore.SectorArea.traceMid
#print axioms Unification.RegistrationCore.SectorArea.outsideBefore
#print axioms Unification.RegistrationCore.SectorArea.outsideAfter
#print axioms Unification.RegistrationCore.SectorArea.outsideAfter_mat
#print axioms Unification.RegistrationCore.SectorArea.outsideBefore_apply
#print axioms Unification.RegistrationCore.SectorArea.outsideBefore_marginals
#print axioms Unification.RegistrationCore.SectorArea.outsideAfter_marginals
#print axioms Unification.RegistrationCore.SectorArea.matrixLog_kron
#print axioms Unification.RegistrationCore.SectorArea.trace_mul_kron_one
#print axioms Unification.RegistrationCore.SectorArea.trace_mul_one_kron
#print axioms Unification.RegistrationCore.SectorArea.modEnergy_kron
#print axioms Unification.RegistrationCore.SectorArea.mutualInfo_eq_relEnt
#print axioms Unification.RegistrationCore.SectorArea.mutualInfo_nonneg
#print axioms Unification.RegistrationCore.SectorArea.margL_kronDensity
#print axioms Unification.RegistrationCore.SectorArea.margM_kronDensity
#print axioms Unification.RegistrationCore.SectorArea.SectorBall.deltaS_links
#print axioms Unification.RegistrationCore.SectorArea.SectorBall.deltaS_matter
#print axioms Unification.RegistrationCore.SectorArea.SectorBall.corr
#print axioms Unification.RegistrationCore.SectorArea.SectorBall.deltaK
#print axioms Unification.RegistrationCore.SectorArea.SectorBall.remainder
#print axioms Unification.RegistrationCore.SectorArea.SectorBall.kEff
#print axioms Unification.RegistrationCore.SectorArea.SectorBall.η
#print axioms Unification.RegistrationCore.SectorArea.SectorBall.SectorDeficit
#print axioms Unification.RegistrationCore.SectorArea.SectorBall.BallModularEnergy
#print axioms Unification.RegistrationCore.SectorArea.SectorBall.ball_entropy_const
#print axioms Unification.RegistrationCore.SectorArea.SectorBall.balance_corr
#print axioms Unification.RegistrationCore.SectorArea.SectorBall.matter_first_law
#print axioms Unification.RegistrationCore.SectorArea.SectorBall.kEff_equation
#print axioms Unification.RegistrationCore.SectorArea.SectorBall.corr_nonneg
#print axioms Unification.RegistrationCore.SectorArea.SectorBall.remainder_nonneg
#print axioms Unification.RegistrationCore.SectorArea.SectorBall.eightPiG
#print axioms Unification.RegistrationCore.SectorArea.SectorBall.einstein_identity
#print axioms Unification.RegistrationCore.SectorArea.SectorBall.einstein_remainder
#print axioms Unification.RegistrationCore.SectorArea.SectorBall.einstein_signed
#print axioms Unification.RegistrationCore.SectorArea.SectorBall.einstein_relative
#print axioms Unification.RegistrationCore.SectorArea.SectorBall.curvQuad_symm
#print axioms Unification.RegistrationCore.SectorArea.SectorBall.readingB_no_gravity
#print axioms Unification.RegistrationCore.SectorArea.SectorBall.einstein_of_uniform
#print axioms Unification.RegistrationCore.SectorArea.SectorBall.einstein_of_loss
#print axioms Unification.RegistrationCore.SectorArea.SectorBall.kCross
#print axioms Unification.RegistrationCore.SectorArea.SectorBall.kCross_equation
#print axioms Unification.RegistrationCore.SectorArea.SectorBall.einstein_cross
#print axioms Unification.RegistrationCore.SectorArea.WholeLinkBallExt.toSectorBall
#print axioms Unification.RegistrationCore.SectorArea.WholeLinkBallExt.toSectorBall_deltaS_links
#print axioms Unification.RegistrationCore.SectorArea.WholeLinkBallExt.toSectorBall_corr
#print axioms Unification.RegistrationCore.SectorArea.WholeLinkBallExt.toSectorBall_deltaK
#print axioms Unification.RegistrationCore.SectorArea.WholeLinkBallExt.toSectorBall_remainder
#print axioms Unification.RegistrationCore.SectorArea.WholeLinkBallExt.kEff
#print axioms Unification.RegistrationCore.SectorArea.WholeLinkBallExt.toSectorBall_kEff
#print axioms Unification.RegistrationCore.SectorArea.WholeLinkBallExt.kEff_equation
#print axioms Unification.RegistrationCore.SectorArea.WholeLinkBallExt.kEff_nonneg
#print axioms Unification.RegistrationCore.SectorArea.WholeLinkBallExt.sectorIsArea_iff
#print axioms Unification.RegistrationCore.SectorArea.WholeLinkBallExt.SectorDeficit
#print axioms Unification.RegistrationCore.SectorArea.WholeLinkBallExt.sectorDeficit_of
#print axioms Unification.RegistrationCore.SectorArea.WholeLinkBallExt.ballModularEnergy_iff
#print axioms Unification.RegistrationCore.SectorArea.WholeLinkBallExt.einstein_remainder_eff
#print axioms Unification.RegistrationCore.SectorArea.WholeLinkBallExt.einstein_relative_eff
#print axioms Unification.RegistrationCore.SectorArea.half_swap_kEff
