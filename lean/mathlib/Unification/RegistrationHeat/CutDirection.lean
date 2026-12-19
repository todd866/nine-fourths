import Unification.RegistrationHeat.FoldedWhole
import Unification.RegistrationHeat.SectorArea
import Unification.RegistrationHeat.IntegerLadder

/-!
# Every cut points toward the whole and none reaches it

Section AV of `docs/REGISTRATION_HEAT.md`. Rung: the whole, as the limit of finite cuts (AS's
`FoldedWhole`), each cut's change in a frame realised by a reversible change of the ball (AP's
`SectorBall`); the geometry at one point.

**§1. The end state of a reversible change is faithful, and so are its marginals.** A unitary
change of the ball from `ρ_L ⊗ ρ` with `ρ_L` maximally mixed and `ρ` faithful ends in a faithful
state (`Sector.joint_faithful`), and a partial trace of a faithful state is faithful
(`posDef_partialTraceRight`, `posDef_partialTraceLeft`). So AP's sign of the correlation,
`I ≥ 0`, holds with no hypothesis (`Sector.corr_nonneg'`).

**§2. One cut, one frame: the defect is `D + I`.** `Carries B Sb u`: the cut `B`'s change in frame
`u` is the reversible change `Sb` of the ball: the same `ħ`, the link sector's entropy change is the
cut's area-side entropy change, and the boost charge moved is the cut's. Then
`defect B u = D + I` (`defect_eq_of_carries`), so `defect ≥ 0` (`defect_nonneg`), and
`defect > 0` when the frame carries matter, `T(u,u) + X ≠ 0` (`defect_pos`). The *shortfall* is
`coef · (8πG (T(u,u) + X)) − coef · (G + λg)(u,u)`: what the matter asks of the curvature, less
what the curvature gives. Under `BallModularEnergy` it is `defect/η − misfit` (`shortfall_eq`),
so in a carried frame it is `≥ −misfit` (`shortfall_ge`) and, with matter in the frame, `> −misfit`
(`shortfall_gt`). The misfit is the cut's link-count grain (AS's `counted`).

**§3. No cut carries every frame.** If `T` is not a multiple of `g`, no sector ball carries a cut in
every rest frame (`no_cut_carries_every_frame`, from AD's `finite_charge_forces_vacuum`): a finite
matter sector has a bounded charge. So the realisation is asked frame by frame, eventually along
the cuts, as AS asks `counted` and `locks`.

**§4. The whole with direction** (`DirectedWhole`): a `FoldedWhole` whose cuts carry each rest frame
from some cut on. With the whole's equation `G + Λg = 8πGT`:
* `shortfall_eq_lam` (THEOREM): every cut's shortfall is one number, the same in every rest frame:
  `coef_n (λ_n + 8πG X_n − Λ)`;
* `direction` (THEOREM): for each rest frame `u₀`, from some cut on, the shortfall in every rest
  frame is `≥ −|misfit_n(u₀)|`: one sign up to the grain;
* `no_map` (THEOREM): if `T` is not a multiple of `g`, from some cut on, every cut lies strictly on
  the short side: some rest frame `u` has `shortfall > −misfit_n(u)`, and the cut's `Equilibrium`
  fails there;
* `toward` (THEOREM): the shortfall per coefficient tends to `0` in every rest frame, and so does
  the grain;
* `points_toward_whole` (THEOREM): the three together;
* `lam_ge` (THEOREM): the cuts' cosmological values `λ_n + 8πG X_n` lie above the whole's `Λ`,
  less the grain per coefficient;
* `remainder_tendsto` (THEOREM): `(D_n + I_n)/coef_n → 0` in every rest frame;
  `not_fixed_fraction` (THEOREM): cuts whose relative entropy stays a fixed fraction `c > 0` of the
  modular energy moved, in a frame whose charge per coefficient stays above `q₀ > 0`, are not a
  directed whole.

**§4′. Consistency, vacuum only.** `flatDirected`: AS's `flatWhole` with the trivial reversible
change in every frame. A directed whole that carries matter is not built here: each carried frame
needs a unitary of the ball whose link-sector entropy drop is exactly a whole number of links while
the matter state stays faithful, so no link end can be made pure (rank), and the exact value needs
a continuity argument along a family of unitaries.

**§5. Which side.** The side is set by Klein's inequality and subadditivity alone. The relative
entropy from a Gibbs reference is `≥ 0` at every `β`, hot side and cold side of the first fold
alike, and `0` only at the reference (`remainder_sign_every_beta`). The first fold's side changes
the size, not the sign: AL's hot side makes `D` small against the signal (`HotSide.hot_side_room`),
AH's cold side keeps it a fixed fraction; AR's fraction `1 − 1/β₀` lies in `(0, 1)` wherever the
integer ladder has a reference state, and there is none for `β₀ ≤ 1` (`integer_fraction_sign`).
What the side does decide is whether the cuts approach the whole at all: a remainder held at a
fixed fraction of the signal is excluded by `not_fixed_fraction`.
-/

namespace Unification.RegistrationCore.CutDirection

open MeasurementAsErasure Matrix Filter Topology Kronecker
open Unification.RegistrationCore.ModularFlow
open Unification.RegistrationCore.EntropyFirstLaw
open Unification.RegistrationCore.CutEntropy
open Unification.RegistrationCore.CutEquilibrium
open Unification.RegistrationCore.CutStationarity (margL margM kronDensity)
open Unification.RegistrationCore.FoldCommitment
open Unification.RegistrationCore.SectorArea
open Unification.EntanglementEquilibrium
open Unification.Jacobson (minkowskiMatrix basisVec)
open scoped ComplexOrder

noncomputable section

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

namespace Sector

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
theorem corr_nonneg' (u : Fin d → ℝ) : 0 ≤ B.corr u :=
  B.corr_nonneg (margL_faithful B u) (margM_faithful B u)

end Sector

/-! ## §2. One cut, one frame: the defect is `D + I`, and the shortfall has a sign -/

section OneCut

variable {d : ℕ} {V L S ι A M : Type*} [DecidableEq V] [Fintype L] [DecidableEq L] [Fintype S]
  [DecidableEq S] [Fintype ι] [DecidableEq ι] [Fintype A] [DecidableEq A] [Nonempty A]
  [Fintype M] [DecidableEq M]
  (B : ExchangeBall d V L S ι) (Sb : SectorBall d A M)

/-- **DEFINITION** (the cut's change in frame `u` is a reversible change of the ball). The sector
ball `Sb` carries the cut `B` in frame `u`: they share `ħ`; the link sector's entropy change in the
reversible change of the ball is the cut's area-side entropy change `δS_area = E · (link gain)`;
and the boost charge the change moves into the matter is the cut's `δK`. What this adds to the
cut: its matter change in frame `u` is a state reached by a unitary of the ball from the product
`ρ_L ⊗ ρ` (premise 0: change before any registration is reversible; premise 18: the exchange
inside the ball leaves no record), not a first-order direction. -/
structure Carries (u : Fin d → ℝ) : Prop where
  ħ_eq : Sb.ħ = B.ħ
  links : Sb.deltaS_links u = B.deltaS_area u
  charge : Sb.deltaK u = B.deltaK u

/-- **THEOREM** (the defect of a carried frame is the relative entropy plus the correlation).
`δS_area + δS_matter = D(σ_u ‖ ρ) + I(σ_u)`. -/
theorem defect_eq_of_carries {u : Fin d → ℝ} (h : Carries B Sb u) :
    defect B u = Sb.remainder u + Sb.corr u := by
  have h1 := Sb.balance_corr u
  have h2 := Sb.matter_first_law u
  rw [defect, B.deltaS_matter_eq, ← h.links, ← h.charge, ← h.ħ_eq]
  linarith

/-- **THEOREM** (the sign, from the second law). In a carried frame the defect is `≥ 0`: Klein's
inequality (`D ≥ 0`) and subadditivity (`I ≥ 0`, `Sector.corr_nonneg'`). -/
theorem defect_nonneg {u : Fin d → ℝ} (h : Carries B Sb u) : 0 ≤ defect B u := by
  rw [defect_eq_of_carries B Sb h]
  exact add_nonneg (Sb.remainder_nonneg u) (Sector.corr_nonneg' Sb u)

/-- **THEOREM** (strict where there is matter). In a carried rest frame with
`T(u,u) + X ≠ 0`, under `BallModularEnergy`, the defect is `> 0`: `D = 0` would return the matter
to its reference state, which moves no charge. -/
theorem defect_pos (hd : 2 ≤ d) (hK : B.BallModularEnergy) {u : Fin d → ℝ} (hu : IsRestFrame u)
    (h : Carries B Sb u) (hq : u ⬝ᵥ (B.stress *ᵥ u) + B.X ≠ 0) : 0 < defect B u := by
  rw [defect_eq_of_carries B Sb h]
  have hD := Sb.remainder_nonneg u
  have hI := Sector.corr_nonneg' Sb u
  rcases hD.lt_or_eq with hD | hD
  · linarith
  · exfalso
    have hσ : margM (Sb.σJ u) = Sb.ρ :=
      ((quantumRelEnt_nonneg_and_eq_zero_iff (ker_of_faithful Sb.faithful _)).2).1 hD.symm
    have hK0 : Sb.deltaK u = 0 := by
      simp only [SectorBall.deltaK, hσ, sub_self]
    have hc : 0 < coef B := areaDeficitCoefficient_pos hd B.ℓ_pos
    have := hK u hu
    rw [← h.charge, hK0] at this
    exact hq (by
      rcases mul_eq_zero.mp this.symm with h0 | h0
      · exact absurd h0 hc.ne'
      · exact h0)

/-- The **shortfall** of the cut in frame `u`: what the matter asks of the curvature, less what the
curvature gives, `coef · 8πG (T(u,u) + X) − coef · (G + λg)(u,u)`. -/
def shortfall (u : Fin d → ℝ) : ℝ :=
  coef B * (coupling B * (u ⬝ᵥ (B.stress *ᵥ u) + B.X)) - coef B * B.curvQuad u

theorem curvQuad_eq {u : Fin d → ℝ} (hu : IsRestFrame u) :
    B.curvQuad u = u ⬝ᵥ (B.einstein *ᵥ u) - B.referenceCurvature := by
  rw [ExchangeBall.curvQuad, Matrix.add_mulVec, dotProduct_add, Matrix.smul_mulVec,
    dotProduct_smul, restFrame_norm hu, smul_eq_mul]
  ring

/-- **THEOREM** (the shortfall is the defect less the grain). Under `BallModularEnergy`, in every
rest frame, `shortfall u = defect u / η − misfit u`. An identity (AS's `frame_identity`). -/
theorem shortfall_eq (hd : 2 ≤ d) (hK : B.BallModularEnergy) {u : Fin d → ℝ}
    (hu : IsRestFrame u) : shortfall B u = defect B u / B.η - misfit B u := by
  have hc : 0 < coef B := areaDeficitCoefficient_pos hd B.ℓ_pos
  have hη := B.η_pos
  have hf := frame_identity B hd hK hu
  rw [Matrix.sub_mulVec, dotProduct_sub, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul] at hf
  rw [shortfall, curvQuad_eq B hu]
  have e : misfit B u / coef B - defect B u / (B.η * coef B) =
      (misfit B u - defect B u / B.η) / coef B := by
    field_simp
  rw [e] at hf
  have hf' := congrArg (fun z => z * coef B) hf
  simp only [div_mul_cancel₀ _ hc.ne'] at hf'
  linarith

/-- **THEOREM** (direction, one cut, one frame). In a carried rest frame the shortfall is at least
minus the grain: `shortfall u ≥ −misfit u ≥ −|misfit u|`. The curvature falls short of what the
matter asks, or exceeds it by no more than the link count's misfit. -/
theorem shortfall_ge (hd : 2 ≤ d) (hK : B.BallModularEnergy) {u : Fin d → ℝ}
    (hu : IsRestFrame u) (h : Carries B Sb u) :
    -|misfit B u| ≤ -misfit B u ∧ -misfit B u ≤ shortfall B u := by
  refine ⟨neg_le_neg (le_abs_self _), ?_⟩
  rw [shortfall_eq B hd hK hu]
  have := div_nonneg (defect_nonneg B Sb h) B.η_pos.le
  linarith

/-- **THEOREM** (strictly on one side, one cut, one frame). In a carried rest frame with matter,
`T(u,u) + X ≠ 0`: `shortfall u > −misfit u`. -/
theorem shortfall_gt (hd : 2 ≤ d) (hK : B.BallModularEnergy) {u : Fin d → ℝ}
    (hu : IsRestFrame u) (h : Carries B Sb u) (hq : u ⬝ᵥ (B.stress *ᵥ u) + B.X ≠ 0) :
    -misfit B u < shortfall B u := by
  rw [shortfall_eq B hd hK hu]
  have := div_pos (defect_pos B Sb hd hK hu h hq) B.η_pos
  linarith

/-! ## §3. No cut carries every frame -/

/-- **THEOREM** (a sector ball carries a cut in every rest frame only for vacuum stress). If one
sector ball carries the cut in every rest frame, under `BallModularEnergy`, then `T ∝ g`: the
matter sector is finite, so the charge it can move is bounded (AD's
`finite_charge_forces_vacuum`), while `coef (T(u,u) + X)` is not. -/
theorem carries_every_frame_vacuum (hd : 2 ≤ d) (hK : B.BallModularEnergy)
    (h : ∀ u, IsRestFrame u → Carries B Sb u) : ∃ c : ℝ, B.stress = c • minkowskiMatrix d :=
  CutStationarity.finite_charge_forces_vacuum hd B.stress B.stress_symm B.X (coef B)
    (areaDeficitCoefficient_pos hd B.ℓ_pos) Sb.ρ Sb.modular.boost (fun u => margM (Sb.σJ u))
    fun u hu => by
      have e := (h u hu).charge
      rw [hK u hu] at e
      exact e

end OneCut

/-! ## §4. The whole with direction -/

/-- **The whole with direction.** A `FoldedWhole` (AS) whose cuts carry each rest frame by a
reversible change of the ball (AP's `SectorBall`, one per cut), from some cut on. The realisation
is asked frame by frame, eventually along the cuts, as AS asks `counted` and `locks`: no single cut
can carry every frame unless `T ∝ g` (`carries_every_frame_vacuum`); AH's `carries_frames` is the
statement that a large enough member of a growing family carries any finite set of frames. -/
structure DirectedWhole (d : ℕ) (V L S ι A M : ℕ → Type*) [∀ n, DecidableEq (V n)]
    [∀ n, Fintype (L n)] [∀ n, DecidableEq (L n)] [∀ n, Fintype (S n)] [∀ n, DecidableEq (S n)]
    [∀ n, Fintype (ι n)] [∀ n, DecidableEq (ι n)] [∀ n, Fintype (A n)] [∀ n, DecidableEq (A n)]
    [∀ n, Nonempty (A n)] [∀ n, Fintype (M n)] [∀ n, DecidableEq (M n)]
    extends FoldedWhole d V L S ι where
  sector : ∀ n, SectorBall d (A n) (M n)
  realised : ∀ u, IsRestFrame u → ∀ᶠ n in atTop, Carries (cut n) (sector n) u

namespace DirectedWhole

variable {d : ℕ} {V L S ι A M : ℕ → Type*} [∀ n, DecidableEq (V n)]
  [∀ n, Fintype (L n)] [∀ n, DecidableEq (L n)] [∀ n, Fintype (S n)] [∀ n, DecidableEq (S n)]
  [∀ n, Fintype (ι n)] [∀ n, DecidableEq (ι n)] [∀ n, Fintype (A n)] [∀ n, DecidableEq (A n)]
  [∀ n, Nonempty (A n)] [∀ n, Fintype (M n)] [∀ n, DecidableEq (M n)]
  (W : DirectedWhole d V L S ι A M)

/-- **THEOREM** (every cut's shortfall is one number). If `G + Λg = 8πG T`, then in every rest
frame the shortfall of cut `n` is `coef_n (λ_n + 8πG X_n − Λ)`: the same in every frame. -/
theorem shortfall_eq_lam {Λ : ℝ} (hΛ : W.G + Λ • minkowskiMatrix d = W.α • W.T) (n : ℕ)
    {u : Fin d → ℝ} (hu : IsRestFrame u) :
    shortfall (W.cut n) u = coef (W.cut n) * (W.lam n - Λ) := by
  have hq := congrArg (fun N => u ⬝ᵥ (N *ᵥ u)) hΛ
  simp only [Matrix.add_mulVec, dotProduct_add, Matrix.smul_mulVec, dotProduct_smul,
    restFrame_norm hu, smul_eq_mul] at hq
  rw [shortfall, curvQuad_eq _ hu, FoldedWhole.lam, W.coupling_cut n, W.G_eq n, W.T_eq n]
  rw [← sub_eq_zero]
  have : u ⬝ᵥ (W.G *ᵥ u) = W.α * u ⬝ᵥ (W.T *ᵥ u) + Λ := by linarith
  rw [this]
  ring

/-- **THEOREM** (the shortfall does not depend on the frame). -/
theorem shortfall_frame_indep (hd : 2 ≤ d) (n : ℕ) {u v : Fin d → ℝ} (hu : IsRestFrame u)
    (hv : IsRestFrame v) : shortfall (W.cut n) u = shortfall (W.cut n) v := by
  obtain ⟨Λ, -, hΛ⟩ := W.einstein hd
  rw [W.shortfall_eq_lam hΛ n hu, W.shortfall_eq_lam hΛ n hv]

/-- **THEOREM** (`direction`: one sign up to the grain, in every frame). For each rest frame `u₀`,
from some cut on, the shortfall in **every** rest frame is at least `−|misfit_n(u₀)|`. One carried
frame fixes the sign for all frames, because the shortfall is the same in all of them. -/
theorem direction (hd : 2 ≤ d) {u₀ : Fin d → ℝ} (hu₀ : IsRestFrame u₀) :
    ∀ᶠ n in atTop, ∀ v, IsRestFrame v → -|misfit (W.cut n) u₀| ≤ shortfall (W.cut n) v := by
  filter_upwards [W.realised u₀ hu₀] with n hn v hv
  rw [W.shortfall_frame_indep hd n hv hu₀]
  have := shortfall_ge (W.cut n) (W.sector n) hd (W.energy n) hu₀ hn
  linarith [this.1, this.2]

/-- **THEOREM** (the cuts' cosmological values lie on one side of the whole's). With `Λ` the
whole's (`FoldedWhole.einstein`): for each rest frame `u₀`, from some cut on,
`λ_n + 8πG X_n ≥ Λ − |misfit_n(u₀)| / coef_n`. -/
theorem lam_ge (hd : 2 ≤ d) {Λ : ℝ} (hΛ : W.G + Λ • minkowskiMatrix d = W.α • W.T)
    {u₀ : Fin d → ℝ} (hu₀ : IsRestFrame u₀) :
    ∀ᶠ n in atTop, Λ - |misfit (W.cut n) u₀| / coef (W.cut n) ≤ W.lam n := by
  filter_upwards [W.direction hd hu₀] with n hn
  have hc : 0 < coef (W.cut n) := areaDeficitCoefficient_pos hd (W.cut n).ℓ_pos
  have h := hn u₀ hu₀
  rw [W.shortfall_eq_lam hΛ n hu₀] at h
  rw [sub_le_iff_le_add, ← sub_le_iff_le_add', le_div_iff₀ hc]
  have e : (Λ - W.lam n) * coef (W.cut n) = -(coef (W.cut n) * (W.lam n - Λ)) := by ring
  linarith

/-- **THEOREM** (two rest frames with different energy densities). If `T` is not a multiple of
`g`, some rest frame sees a different `T(u,u)` from `e₀`. -/
theorem exists_frame_ne (hd : 2 ≤ d) (hT : ¬ ∃ c : ℝ, W.T = c • minkowskiMatrix d) :
    ∃ u, IsRestFrame u ∧
      u ⬝ᵥ (W.T *ᵥ u) ≠ basisVec (z0 hd) ⬝ᵥ (W.T *ᵥ basisVec (z0 hd)) := by
  obtain ⟨u, hu, hbig⟩ := unbounded_of_not_smul hd W.T W.T_symm hT
    |basisVec (z0 hd) ⬝ᵥ (W.T *ᵥ basisVec (z0 hd))|
  exact ⟨u, hu, fun h => by rw [h] at hbig; exact lt_irrefl _ hbig⟩

/-- **THEOREM** (`no_map`: strictly on one side). If `T` is not a multiple of `g`, then from some
cut on, every cut has a rest frame `u` in which its defect is strictly positive, so its
`Equilibrium` fails, and its shortfall in **every** rest frame is strictly above `−misfit_n(u)`. -/
theorem no_map (hd : 2 ≤ d) (hT : ¬ ∃ c : ℝ, W.T = c • minkowskiMatrix d) :
    ∀ᶠ n in atTop, ∃ u, IsRestFrame u ∧ 0 < defect (W.cut n) u ∧
      ¬ (W.cut n).Equilibrium ∧
      ∀ v, IsRestFrame v → -misfit (W.cut n) u < shortfall (W.cut n) v := by
  set e₀ : Fin d → ℝ := basisVec (z0 hd)
  have he₀ : IsRestFrame e₀ := isRestFrame_time hd
  obtain ⟨u₁, hu₁, hne⟩ := W.exists_frame_ne hd hT
  filter_upwards [W.realised e₀ he₀, W.realised u₁ hu₁] with n h0 h1
  set B := W.cut n
  have key : ∀ u, IsRestFrame u → Carries B (W.sector n) u →
      u ⬝ᵥ (B.stress *ᵥ u) + B.X ≠ 0 →
      ∃ u, IsRestFrame u ∧ 0 < defect B u ∧ ¬ B.Equilibrium ∧
        ∀ v, IsRestFrame v → -misfit B u < shortfall B v := by
    intro u hu hc hq
    have hpos := defect_pos B (W.sector n) hd (W.energy n) hu hc hq
    refine ⟨u, hu, hpos, fun hE => ?_, fun v hv => ?_⟩
    · have := hE u hu
      rw [defect] at hpos
      linarith
    · rw [W.shortfall_frame_indep hd n hv hu]
      exact shortfall_gt B (W.sector n) hd (W.energy n) hu hc hq
  by_cases hq0 : e₀ ⬝ᵥ (B.stress *ᵥ e₀) + B.X = 0
  · refine key u₁ hu₁ h1 fun hq1 => hne ?_
    rw [W.T_eq n] at hq0 hq1
    linarith
  · exact key e₀ he₀ h0 hq0

/-- **THEOREM** (`toward`). In every rest frame the shortfall per deficit coefficient tends to `0`,
and so does the grain (`counted`). -/
theorem toward (hd : 2 ≤ d) {u : Fin d → ℝ} (hu : IsRestFrame u) :
    Tendsto (fun n => shortfall (W.cut n) u / coef (W.cut n)) atTop (𝓝 0) := by
  obtain ⟨Λ, hlim, hΛ⟩ := W.einstein hd
  have e : ∀ n, shortfall (W.cut n) u / coef (W.cut n) = W.lam n - Λ := fun n => by
    have hc : 0 < coef (W.cut n) := areaDeficitCoefficient_pos hd (W.cut n).ℓ_pos
    rw [W.shortfall_eq_lam hΛ n hu, mul_div_cancel_left₀ _ hc.ne']
  simp_rw [e]
  simpa using hlim.sub_const Λ

/-- **THEOREM** (`points_toward_whole`). For a directed whole:
* Einstein's equation `G + Λg = 8πG T` holds, with `λ_n + 8πG X_n → Λ`;
* every cut's shortfall is the same in every rest frame;
* direction: for each rest frame `u₀`, from some cut on, the shortfall in every rest frame is
  `≥ −|misfit_n(u₀)|`;
* toward: the shortfall per coefficient and the grain per coefficient both tend to `0` in every
  rest frame;
* no map: if `T` is not a multiple of `g`, from some cut on, some rest frame has strictly positive
  defect and every frame's shortfall lies strictly above that frame's grain. -/
theorem points_toward_whole (hd : 2 ≤ d) :
    ∃ Λ : ℝ, W.G + Λ • minkowskiMatrix d = W.α • W.T ∧ Tendsto W.lam atTop (𝓝 Λ) ∧
      (∀ n u v, IsRestFrame u → IsRestFrame v →
        shortfall (W.cut n) u = shortfall (W.cut n) v) ∧
      (∀ u₀, IsRestFrame u₀ → ∀ᶠ n in atTop, ∀ v, IsRestFrame v →
        -|misfit (W.cut n) u₀| ≤ shortfall (W.cut n) v) ∧
      (∀ u, IsRestFrame u →
        Tendsto (fun n => shortfall (W.cut n) u / coef (W.cut n)) atTop (𝓝 0) ∧
        Tendsto (fun n => misfit (W.cut n) u / coef (W.cut n)) atTop (𝓝 0)) ∧
      ((¬ ∃ c : ℝ, W.T = c • minkowskiMatrix d) → ∀ᶠ n in atTop, ∃ u, IsRestFrame u ∧
        0 < defect (W.cut n) u ∧ ∀ v, IsRestFrame v →
          -misfit (W.cut n) u < shortfall (W.cut n) v) := by
  obtain ⟨Λ, hlim, hΛ⟩ := W.einstein hd
  refine ⟨Λ, hΛ, hlim, fun n u v hu hv => W.shortfall_frame_indep hd n hu hv,
    fun u₀ hu₀ => W.direction hd hu₀, fun u hu => ⟨W.toward hd hu, W.counted u hu⟩,
    fun hT => ?_⟩
  filter_upwards [W.no_map hd hT] with n hn
  obtain ⟨u, hu, hpos, -, hv⟩ := hn
  exact ⟨u, hu, hpos, hv⟩

/-- **THEOREM** (no single cut carries the whole). If `T` is not a multiple of `g`, no cut carries
every rest frame. -/
theorem no_cut_carries_every_frame (hd : 2 ≤ d) (hT : ¬ ∃ c : ℝ, W.T = c • minkowskiMatrix d)
    (n : ℕ) : ¬ ∀ u, IsRestFrame u → Carries (W.cut n) (W.sector n) u := fun h =>
  hT (W.T_eq n ▸ carries_every_frame_vacuum (W.cut n) (W.sector n) hd (W.energy n) h)

/-- **THEOREM** (the remainder per coefficient vanishes along the cuts). In every rest frame,
`(D_n(u) + I_n(u)) / coef_n → 0`: from some cut on it is the defect per coefficient (`locks`). -/
theorem remainder_tendsto {u : Fin d → ℝ} (hu : IsRestFrame u) :
    Tendsto (fun n => ((W.sector n).remainder u + (W.sector n).corr u) / coef (W.cut n)) atTop
      (𝓝 0) := by
  refine (W.locks u hu).congr' ?_
  filter_upwards [W.realised u hu] with n hn
  rw [defect_eq_of_carries (W.cut n) (W.sector n) hn]

/-- **THEOREM** (a fixed remainder fraction is not a directed whole). If in some rest frame the
matter's charge per coefficient stays above `q₀ > 0` and, from some cut on, the relative entropy
is at least a fixed fraction `c > 0` of the modular energy moved, `D ≥ c · (2π/ħ) δK`, the cuts
do not approach the whole: `False`. AH's `two_pi_third` (prime cuts at `β = 2π`, `c = 1/3`) and
AR's `ratio_tendsto` (the integers at `β₀ > 1`, `c → 1 − 1/β₀`) are of this kind; AL's hot side
(`hot_side_room`) is not. -/
theorem not_fixed_fraction (hd : 2 ≤ d) {u : Fin d → ℝ} (hu : IsRestFrame u) {c q₀ : ℝ}
    (hc : 0 < c) (hq₀ : 0 < q₀) (hq : ∀ n, q₀ ≤ u ⬝ᵥ (W.T *ᵥ u) + (W.cut n).X)
    (hD : ∀ᶠ n in atTop, c * (2 * Real.pi / W.ħ * (W.sector n).deltaK u) ≤
      (W.sector n).remainder u) : False := by
  have hpos : 0 < c * (2 * Real.pi / W.ħ) * q₀ := by have := W.ħ_pos; positivity
  have hlim := W.remainder_tendsto hu
  have hev := hlim.eventually (gt_mem_nhds hpos)
  obtain ⟨n, h1, h2, h3⟩ := (hev.and (hD.and (W.realised u hu))).exists
  have hcf : 0 < coef (W.cut n) := areaDeficitCoefficient_pos hd (W.cut n).ℓ_pos
  have hK := W.energy n u hu
  rw [← h3.charge, W.T_eq n] at hK
  rw [hK] at h2
  have hI := Sector.corr_nonneg' (W.sector n) u
  rw [div_lt_iff₀ hcf] at h1
  have := hq n
  have hp : 0 < 2 * Real.pi / W.ħ := by have := W.ħ_pos; positivity
  have : c * (2 * Real.pi / W.ħ) * q₀ * coef (W.cut n) ≤
      c * (2 * Real.pi / W.ħ * (coef (W.cut n) * (u ⬝ᵥ (W.T *ᵥ u) + (W.cut n).X))) := by
    have := mul_le_mul_of_nonneg_left (hq n) (mul_nonneg (mul_nonneg hc.le hp.le) hcf.le)
    nlinarith
  linarith

end DirectedWhole

/-! ## §4′. Consistency: a directed whole for flat space -/

section Flat

open Unification.RegistrationCore.UnboundedModes
open Unification.RegistrationCore.FoldThermo (gibbs gibbs_faithful)

/-- The trivial reversible change: one link end, one matter level, `U = 1`. -/
def flatSector (d : ℕ) (ℓ : ℝ) (hℓ : 0 < ℓ) : SectorBall d Unit Unit where
  einstein := 0
  stress := 0
  einstein_symm := Matrix.isSymm_zero
  stress_symm := Matrix.isSymm_zero
  ħ := 1
  ħ_pos := one_pos
  ℓ := ℓ
  ℓ_pos := hℓ
  referenceCurvature := 0
  X := 0
  E := Real.log 2
  E_pos := Real.log_pos one_lt_two
  a := Real.log 2
  a_pos := Real.log_pos one_lt_two
  ρL := maxMixed Unit
  cL := (Fintype.card Unit : ℝ)⁻¹
  ρL_scalar := rfl
  ρ := gibbs (fun _ : Unit => (0 : ℝ)) (2 * Real.pi * 0 / 1)
  faithful := gibbs_faithful _ _
  modular := gibbsBoost (fun _ : Unit => (0 : ℝ)) one_pos 0
  modular_ħ := rfl
  σJ := fun _ => kronDensity (maxMixed Unit) (gibbs (fun _ : Unit => (0 : ℝ)) (2 * Real.pi * 0 / 1))
  U := fun _ => 1
  U_unitary := fun _ => by simp
  joint := fun _ => by simp [kronDensity]

theorem flat_carries (d : ℕ) (ℓ : ℝ) (hℓ : 0 < ℓ) (u : Fin d → ℝ) :
    Carries (flatCut d ℓ hℓ) (flatSector d ℓ hℓ) u where
  ħ_eq := rfl
  links := by
    rw [ExchangeBall.deltaS_area_links]
    simp [SectorBall.deltaS_links, flatSector, margL_kronDensity, ExchangeBall.linkGain, flatCut]
  charge := by
    simp [SectorBall.deltaK, flatSector, margM_kronDensity, ExchangeBall.deltaK, flatCut]

/-- **THEOREM-by-construction** (consistency, vacuum only). AS's `flatWhole` with the trivial
reversible change in every frame. A directed whole carrying matter is not built here. -/
def flatDirected (d : ℕ) (ℓ : ℝ) (hℓ : 0 < ℓ) :
    DirectedWhole d (fun _ => Unit) (fun _ => Unit) (fun _ => Fin 2) (fun _ => Unit)
      (fun _ => Unit) (fun _ => Unit) where
  toFoldedWhole := flatWhole d ℓ hℓ
  sector := fun _ => flatSector d ℓ hℓ
  realised := fun u _ => Filter.Eventually.of_forall fun _ => flat_carries d ℓ hℓ u

end Flat

/-! ## §5. Which side: the second law alone fixes it -/

section Side

open Unification.RegistrationCore.FoldThermo (gibbs gibbs_faithful)

/-- **THEOREM** (the remainder's sign at every `β`). For a finite matter sector with energies
`E` and a Gibbs reference at any `β` (hot side or cold side of the first fold, or negative), the
relative entropy of any state from the reference is `≥ 0`, and `0` only at the reference. The
side of the first fold changes the size of `D`, never its sign. -/
theorem remainder_sign_every_beta {κ : Type*} [Fintype κ] [DecidableEq κ] [Nonempty κ] (E : κ → ℝ) (β : ℝ)
    (σ : DensityMatrix κ) :
    0 ≤ quantumRelEnt σ (gibbs E β) ∧ (quantumRelEnt σ (gibbs E β) = 0 ↔ σ = gibbs E β) :=
  quantumRelEnt_nonneg_and_eq_zero_iff (ker_of_faithful (gibbs_faithful E β) σ)

/-- **THEOREM** (AR's fraction keeps its sign). The integer ladder's remainder fraction
`1 − 1/β₀` (`IntegerLadder.ratio_tendsto`) lies strictly between `0` and `1` wherever the ladder
has a reference state, `β₀ > 1`; for `β₀ ≤ 1` there is no reference state
(`IntegerLadder.not_summable_hot`), so the fraction never takes the other sign. -/
theorem integer_fraction_sign (β₀ : ℝ) :
    (1 < β₀ → 0 < 1 - 1 / β₀ ∧ 1 - 1 / β₀ < 1) ∧
      (β₀ ≤ 1 → ¬ InfiniteLadder.PartitionSummable IntegerLadder.logN β₀) := by
  refine ⟨fun h => ⟨?_, ?_⟩, fun h => IntegerLadder.not_summable_hot h⟩
  · have : 1 / β₀ < 1 := by rw [div_lt_one (by linarith)]; exact h
    linarith
  · have : 0 < 1 / β₀ := by positivity
    linarith

end Side

end

end Unification.RegistrationCore.CutDirection

#print axioms Unification.RegistrationCore.CutDirection.posDef_partialTraceRight
#print axioms Unification.RegistrationCore.CutDirection.posDef_partialTraceLeft
#print axioms Unification.RegistrationCore.CutDirection.Sector.ρL_faithful
#print axioms Unification.RegistrationCore.CutDirection.Sector.joint_faithful
#print axioms Unification.RegistrationCore.CutDirection.Sector.margL_faithful
#print axioms Unification.RegistrationCore.CutDirection.Sector.margM_faithful
#print axioms Unification.RegistrationCore.CutDirection.Sector.corr_nonneg'
#print axioms Unification.RegistrationCore.CutDirection.defect_eq_of_carries
#print axioms Unification.RegistrationCore.CutDirection.defect_nonneg
#print axioms Unification.RegistrationCore.CutDirection.defect_pos
#print axioms Unification.RegistrationCore.CutDirection.curvQuad_eq
#print axioms Unification.RegistrationCore.CutDirection.shortfall_eq
#print axioms Unification.RegistrationCore.CutDirection.shortfall_ge
#print axioms Unification.RegistrationCore.CutDirection.shortfall_gt
#print axioms Unification.RegistrationCore.CutDirection.carries_every_frame_vacuum
#print axioms Unification.RegistrationCore.CutDirection.DirectedWhole.shortfall_eq_lam
#print axioms Unification.RegistrationCore.CutDirection.DirectedWhole.shortfall_frame_indep
#print axioms Unification.RegistrationCore.CutDirection.DirectedWhole.direction
#print axioms Unification.RegistrationCore.CutDirection.DirectedWhole.lam_ge
#print axioms Unification.RegistrationCore.CutDirection.DirectedWhole.exists_frame_ne
#print axioms Unification.RegistrationCore.CutDirection.DirectedWhole.no_map
#print axioms Unification.RegistrationCore.CutDirection.DirectedWhole.toward
#print axioms Unification.RegistrationCore.CutDirection.DirectedWhole.points_toward_whole
#print axioms Unification.RegistrationCore.CutDirection.DirectedWhole.no_cut_carries_every_frame
#print axioms Unification.RegistrationCore.CutDirection.DirectedWhole.remainder_tendsto
#print axioms Unification.RegistrationCore.CutDirection.DirectedWhole.not_fixed_fraction
#print axioms Unification.RegistrationCore.CutDirection.flat_carries
#print axioms Unification.RegistrationCore.CutDirection.flatDirected
#print axioms Unification.RegistrationCore.CutDirection.remainder_sign_every_beta
#print axioms Unification.RegistrationCore.CutDirection.integer_fraction_sign
