import Unification.RegistrationHeat.Whole
import Unification.RegistrationHeat.BoostedDeficit

/-!
# One cut in one frame: Einstein's equation to within what the cut leaves over

**Given.** A whole in four dimensions, one of its cuts `n`, and a rest frame `u`.

**Assumed.** In that frame, links count area (`Whole.LossIsArea`), and the ball is small against the curvature.

**Proved.** `Whole.frame_equation`: the equation in that frame, with the error written out (`Whole.slack`).
`Whole.einstein_within_window`: every entry of Einstein's equation from one cut and ten frames.
`Whole.hamiltonian_from_links`: at a point of a conformally flat static slice, the scalar curvature of the links' own
metric is twice the coupling times the energy density, plus the cosmological part.

**Not shown.** The error grows with the boost, so no single cut does this for every frame (`Whole.no_cut_area`).
-/

namespace Unification.RegistrationCore.Whole

open Matrix
open Unification.Jacobson (minkowskiMatrix minkowskiMatrix_isSymm basisVec)
open Unification.EntanglementEquilibrium Unification.Geometry Unification.Geometry.GaussPoint
open BoostedDeficit (probes probes_rest entries_of_probes)
open LinkHamiltonian (frameT frameT_00 quad_e0)

noncomputable section

variable {A M : ℕ → Type*} [∀ n, Fintype (A n)] [∀ n, DecidableEq (A n)] [∀ n, Fintype (M n)]
  [∀ n, DecidableEq (M n)] (W : Whole 4 A M) (n : ℕ)

/-- What cut `n` leaves over in frame `u`: the grain `τ` of the links, the next order of the sphere, the waste, and
the error of the charge. -/
def slack (R K' τ : ℝ) (u : Fin 4 → ℝ) : ℝ :=
  τ / W.w n + 9 / 2 * (((R / 6) ^ 2 + K' ^ 2) * (W.ball n).ℓ ^ 2) + W.η⁻¹ * W.wasted n u + W.α * |W.chargeErr n u|

/-- **One cut, one frame.** `R` is the scalar curvature of the frame's slice and `K'` that of the reference. -/
theorem frame_equation {R K' τ : ℝ} (hK : 16 * |R / 6| * (W.ball n).ℓ ^ 2 ≤ 1)
    (hK' : 16 * |K'| * (W.ball n).ℓ ^ 2 ≤ 1) {u : Fin 4 → ℝ} (h : W.LossIsArea n R K' τ u) :
    |R / 2 - 3 * K' - W.α * (u ⬝ᵥ (W.T *ᵥ u))| ≤ W.slack n R K' τ u := by
  have h1 := W.curvature_of_loss hK hK' h
  have h2 := W.identity (by norm_num) n u
  rw [areaErr, Matrix.sub_mulVec, dotProduct_sub, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul] at h2
  have h3 : 0 ≤ W.η⁻¹ * W.wasted n u := mul_nonneg (inv_nonneg.mpr W.η_pos.le)
    (div_nonneg ((W.ball n).waste_nonneg u) (W.w_pos (by norm_num) n).le)
  have h4 : |W.α * W.chargeErr n u| = W.α * |W.chargeErr n u| := by rw [abs_mul, abs_of_pos W.α_pos]
  rw [slack, ← h4]
  rw [abs_le] at h1 ⊢
  constructor <;> linarith [neg_abs_le (W.α * W.chargeErr n u), le_abs_self (W.α * W.chargeErr n u), h1.1, h1.2]

/-- **The whole tensor from one cut and ten frames.** -/
theorem einstein_within_window (P : PointCurvature 4) (hG : W.G = P.einstein) {K' τ ε : ℝ}
    (hK' : 16 * |K'| * (W.ball n).ℓ ^ 2 ≤ 1)
    (hR : ∀ u ∈ probes, 16 * |sliceScalar P u / 6| * (W.ball n).ℓ ^ 2 ≤ 1)
    (hc : ∀ u ∈ probes, W.LossIsArea n (sliceScalar P u) K' τ u)
    (hε : ∀ u ∈ probes, W.slack n (sliceScalar P u) K' τ u ≤ ε) :
    ∀ a b, |(W.G + (3 * K') • minkowskiMatrix 4 - W.α • W.T) a b| ≤ 8 * ε := by
  refine entries_of_probes _ ((W.G_symm.add ((minkowskiMatrix_isSymm 4).smul _)).sub (W.T_symm.smul _))
    fun u hu => ?_
  have hr := (probes_rest u hu).1
  refine (le_of_eq (congrArg _ ?_)).trans ((W.frame_equation n (hR u hu) hK' (hc u hu)).trans (hε u hu))
  rw [Matrix.sub_mulVec, Matrix.add_mulVec, dotProduct_sub, dotProduct_add, Matrix.smul_mulVec, Matrix.smul_mulVec,
    dotProduct_smul, dotProduct_smul, show u ⬝ᵥ (minkowskiMatrix 4 *ᵥ u) = -1 from hr, smul_eq_mul, smul_eq_mul,
    gauss_scalar P hr, hG]
  ring

/-- **The Hamiltonian constraint from links**, at a point of a conformally flat static slice. -/
theorem hamiltonian_from_links {P : Type*} [Preorder P] {U V : Scalar (3 + 1)}
    (Lk : LinkCurvature.ConformalLinks P U V) (hV : D 0 V = 0) {T : Tensor (3 + 1)} {p : Vec (3 + 1)} {K' τ : ℝ}
    (hT : W.T = frameT U V T p) (hK : 16 * |StaticConformal.scalarH V p / 6| * (W.ball n).ℓ ^ 2 ≤ 1)
    (hK' : 16 * |K'| * (W.ball n).ℓ ^ 2 ≤ 1)
    (h : W.LossIsArea n (StaticConformal.scalarH V p) K' τ (basisVec 0)) :
    ev p V = Real.log (LinkCrofton.linkCount (Lk.μ p) LinkCrofton.e₀) / 2 ∧
      |ev p (scalarCurvature (StaticConformal.confStatic 0 V)) - 2 * W.α * StaticConformal.rho U T p - 6 * K'| ≤
        2 * W.slack n (StaticConformal.scalarH V p) K' τ (basisVec 0) := by
  have hb := W.frame_equation n hK hK' h
  rw [quad_e0, hT, frameT_00] at hb
  rw [← StaticConformal.scalarH_eq hV]
  refine ⟨Lk.V_of_links p, ?_⟩
  rw [abs_le] at hb ⊢
  constructor <;> linarith [hb.1, hb.2]

end

end Unification.RegistrationCore.Whole
