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

end SectorBall

end Ball

/-! ## §1. Faithful end states and faithful marginals -/

section Faithful

variable {A B : Type*} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]

/-- The vector `x ⊗ e_b`. -/
def tensorRight (x : A → ℂ) (b : B) : A × B → ℂ := fun p => if p.2 = b then x p.1 else 0

/-- The vector `e_a ⊗ y`. -/
def tensorLeft (y : B → ℂ) (a : A) : A × B → ℂ := fun p => if p.1 = a then y p.2 else 0

omit [DecidableEq A] in
theorem quad_tensorRight (X : Matrix (A × B) (A × B) ℂ) (x : A → ℂ) (b : B) :
    star (tensorRight x b) ⬝ᵥ (X *ᵥ tensorRight x b) =
      ∑ a, ∑ a', star (x a) * (X (a, b) (a', b) * x a') := by
  simp only [dotProduct, mulVec, tensorRight, Fintype.sum_prod_type, Pi.star_apply,
    apply_ite star, star_zero, ite_mul, zero_mul, mul_ite, mul_zero, Finset.sum_ite_irrel,
    Finset.sum_const_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true, Finset.mul_sum]

omit [DecidableEq B] in
theorem quad_tensorLeft (X : Matrix (A × B) (A × B) ℂ) (y : B → ℂ) (a : A) :
    star (tensorLeft y a) ⬝ᵥ (X *ᵥ tensorLeft y a) =
      ∑ b, ∑ b', star (y b) * (X (a, b) (a, b') * y b') := by
  simp only [dotProduct, mulVec, tensorLeft, Fintype.sum_prod_type, Pi.star_apply,
    apply_ite star, star_zero, ite_mul, zero_mul, mul_ite, mul_zero, Finset.sum_ite_irrel,
    Finset.sum_const_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true, Finset.mul_sum]

omit [DecidableEq A] in
theorem quad_partialTraceRight (X : Matrix (A × B) (A × B) ℂ) (x : A → ℂ) :
    star x ⬝ᵥ (partialTraceRight X *ᵥ x) =
      ∑ b, star (tensorRight x b) ⬝ᵥ (X *ᵥ tensorRight x b) := by
  simp only [quad_tensorRight]
  simp only [dotProduct, mulVec, partialTraceRight, of_apply, Pi.star_apply, Finset.mul_sum,
    Finset.sum_mul]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun _ _ => ?_
  rw [Finset.sum_comm]

omit [DecidableEq B] in
theorem quad_partialTraceLeft (X : Matrix (A × B) (A × B) ℂ) (y : B → ℂ) :
    star y ⬝ᵥ (partialTraceLeft X *ᵥ y) =
      ∑ a, star (tensorLeft y a) ⬝ᵥ (X *ᵥ tensorLeft y a) := by
  simp only [quad_tensorLeft]
  simp only [dotProduct, mulVec, partialTraceLeft, of_apply, Pi.star_apply, Finset.mul_sum,
    Finset.sum_mul]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun _ _ => ?_
  rw [Finset.sum_comm]

omit [Fintype A] [DecidableEq A] [Fintype B] in
theorem tensorRight_ne_zero {x : A → ℂ} (hx : x ≠ 0) (b : B) : tensorRight x b ≠ 0 := by
  intro h
  apply hx
  funext a
  have := congrFun h (a, b)
  simpa [tensorRight] using this

omit [Fintype A] [Fintype B] [DecidableEq B] in
theorem tensorLeft_ne_zero {y : B → ℂ} (hy : y ≠ 0) (a : A) : tensorLeft y a ≠ 0 := by
  intro h
  apply hy
  funext b
  have := congrFun h (a, b)
  simpa [tensorLeft] using this

omit [DecidableEq A] in
/-- **THEOREM** (a partial trace of a faithful state is faithful). -/
theorem posDef_partialTraceRight [Nonempty B] {X : Matrix (A × B) (A × B) ℂ} (hX : X.PosDef) :
    (partialTraceRight X).PosDef := by
  refine PosDef.of_dotProduct_mulVec_pos ?_ fun x hx => ?_
  · rw [partialTraceRight_eq_quantum]
    exact (Quantum.partialTraceRight_posSemidef hX.posSemidef).isHermitian
  · rw [quad_partialTraceRight]
    exact Finset.sum_pos (fun b _ => hX.dotProduct_mulVec_pos (tensorRight_ne_zero hx b))
      Finset.univ_nonempty

omit [DecidableEq B] in
/-- **THEOREM** (the other partial trace). -/
theorem posDef_partialTraceLeft [Nonempty A] {X : Matrix (A × B) (A × B) ℂ} (hX : X.PosDef) :
    (partialTraceLeft X).PosDef := by
  refine PosDef.of_dotProduct_mulVec_pos ?_ fun y hy => ?_
  · rw [partialTraceLeft_eq_quantum]
    exact (Quantum.partialTraceLeft_posSemidef hX.posSemidef).isHermitian
  · rw [quad_partialTraceLeft]
    exact Finset.sum_pos (fun a _ => hX.dotProduct_mulVec_pos (tensorLeft_ne_zero hy a))
      Finset.univ_nonempty

end Faithful

namespace SectorBall
open Unification.EntanglementEquilibrium

variable {d : ℕ} {A ι : Type*} [Fintype A] [DecidableEq A] [Nonempty A] [Fintype ι] [DecidableEq ι]
  (B : SectorBall d A ι)

/-- **THEOREM**. The link sector's start state `c_L · 1` is faithful. -/
theorem ρL_faithful : Faithful B.ρL := by
  have htr := B.ρL.trace_eq_one
  rw [B.ρL_scalar, trace_smul, trace_one, smul_eq_mul] at htr
  have hcard : (0 : ℝ) < Fintype.card A := by exact_mod_cast Fintype.card_pos
  have hc : (0 : ℝ) < B.cL := by
    have h1 : B.cL * (Fintype.card A : ℝ) = 1 := by
      have := congrArg Complex.re htr
      simpa using this
    by_contra h
    push Not at h
    nlinarith
  show B.ρL.mat.PosDef
  rw [B.ρL_scalar]
  exact PosDef.one.smul (Complex.zero_lt_real.mpr hc)

/-- **THEOREM** (the end state of a reversible change from a faithful product is faithful). -/
theorem joint_faithful (u : Fin d → ℝ) : (B.σJ u).mat.PosDef := by
  rw [B.joint u]
  have h0 : (B.ρL.mat ⊗ₖ B.ρ.mat).PosDef := (ρL_faithful B).kronecker B.faithful
  have hU : B.U u * (B.U u)ᴴ = 1 := mul_eq_one_comm.mp (B.U_unitary u)
  refine h0.mul_mul_conjTranspose_same fun v w hvw => ?_
  have := congrArg (fun z => z ᵥ* (B.U u)ᴴ) hvw
  simpa [vecMul_vecMul, hU] using this

/-- **THEOREM**. The end state's link marginal is faithful. -/
theorem margL_faithful (u : Fin d → ℝ) : Faithful (margL (B.σJ u)) := by
  have : Nonempty ι := by
    by_contra h
    rw [not_nonempty_iff] at h
    have := B.ρ.trace_eq_one
    simp [Matrix.trace] at this
  exact posDef_partialTraceRight (joint_faithful B u)

/-- **THEOREM**. The end state's matter marginal is faithful. -/
theorem margM_faithful (u : Fin d → ℝ) : Faithful (margM (B.σJ u)) :=
  posDef_partialTraceLeft (joint_faithful B u)

/-- **THEOREM** (AP's sign of the correlation, with no hypothesis). `I(σ_u) ≥ 0` in every frame. -/
theorem corr_nonneg_all (u : Fin d → ℝ) : 0 ≤ B.corr u :=
  B.corr_nonneg (margL_faithful B u) (margM_faithful B u)

end SectorBall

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
#print axioms Unification.RegistrationCore.SectorArea.SectorBall.ball_entropy_const
#print axioms Unification.RegistrationCore.SectorArea.SectorBall.balance_corr
#print axioms Unification.RegistrationCore.SectorArea.SectorBall.matter_first_law
#print axioms Unification.RegistrationCore.SectorArea.SectorBall.kEff_equation
#print axioms Unification.RegistrationCore.SectorArea.SectorBall.corr_nonneg
#print axioms Unification.RegistrationCore.SectorArea.SectorBall.remainder_nonneg
#print axioms Unification.RegistrationCore.SectorArea.SectorBall.curvQuad_symm
#print axioms Unification.RegistrationCore.SectorArea.SectorBall.readingB_no_gravity
#print axioms Unification.RegistrationCore.SectorArea.half_swap_kEff
