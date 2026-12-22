import Unification.RegistrationHeat.Whole
import Unification.RegistrationHeat.BoostedDeficit

/-!
# One cut, one rest frame: Einstein's equation to within what the cut leaves over

**Given.** One ball (`SectorArea.SectorBall`) with `d = 4`, small against both curvatures below.

**Assumed.** `LossIsArea` in the frame `u`, to within `τ`: the links' entropy change over `η` is the
difference in area between a small sphere in a slice of scalar curvature `R` and one in a reference
slice of constant curvature `K'`. For a point with curvature, `R` is that of the frame's own slice.

**Proved.** `frame_equation`: for any number `q`, `R/2 − 3K' = 8πG q` to within `slack`. The slack
adds four errors per unit of the ball's weight: `τ`, the next order in the radius, the waste, and
how far the matter's charge is from `q`. `einstein_within_window`: ten such frames bound every entry
of Einstein's equation. `hamiltonian_from_links`: the static frame of a conformally flat slice gives
the Hamiltonian constraint.

**NOT SHOWN.** That the slack is small for any matter. If `T` is not a multiple of the metric, no
single cut makes it small in every frame (`Whole.Cuts.no_cut_charge`).
-/

namespace Unification.RegistrationCore.Whole

open Matrix
open Unification.Jacobson (minkowskiMatrix minkowskiMatrix_isSymm)
open Unification.EntanglementEquilibrium
open Unification.RegistrationCore.SectorArea (SectorBall)
open Unification.Geometry Unification.Geometry.GaussPoint Unification.Geometry.NormalJet
open Unification.RegistrationCore.BoostedDeficit (probes probes_rest entries_of_probes)
open Unification.RegistrationCore.LinkHamiltonian

noncomputable section

variable {A M : Type*} [Fintype A] [DecidableEq A] [Nonempty A] [Fintype M] [DecidableEq M]
  (B : SectorBall 4 A M)

/-- `8πG` of one ball, `G = 1/(4ħη)`. -/
def coupling : ℝ := 8 * Real.pi * Unification.Jacobson.newtonG B.ħ B.η

/-- What one cut leaves over in frame `u`, per unit of the ball's weight: the tolerance `τ`, the
sphere's next order in `ℓ`, the waste, and how far the matter's charge is from `q`. -/
def slack (κ K' τ q : ℝ) (u : Fin 4 → ℝ) : ℝ :=
  τ / co B + 9 / 2 * ((κ ^ 2 + K' ^ 2) * B.ℓ ^ 2) + B.η⁻¹ * ((B.remainder u + B.corr u) / co B) +
    coupling B * |B.deltaK u / co B - q|

/-- **One cut, one frame.** Let the ball be small against the curvature `R` of a slice and against
the reference `K'`. If the links lose what the small sphere of the slice lacks against the
reference, then `R/2 − 3K' = 8πG q` to within `slack`, for any `q`. It is used with
`q = T(u,u) + X`. -/
theorem frame_equation {R K' τ q : ℝ} (hK : 16 * |R / 6| * B.ℓ ^ 2 ≤ 1)
    (hK' : 16 * |K'| * B.ℓ ^ 2 ≤ 1) {u : Fin 4 → ℝ} (h : LossIsArea B R K' τ u) :
    |R / 2 - 3 * K' - coupling B * q| ≤ slack B (R / 6) K' τ q u := by
  obtain ⟨r, r', h1, h2, h3, h4, h5, h6, h7⟩ := h
  have hc : 0 < co B := areaDeficitCoefficient_pos (by norm_num) B.ℓ_pos
  have g1 := poly_deficit_bound B.ℓ_pos hK h1 h2 h3
  have g2 := poly_deficit_bound B.ℓ_pos hK' h4 h5 h6
  have hη : 0 < B.η := div_pos B.E_pos B.a_pos
  have hħ := B.ħ_pos
  have hα : 0 < coupling B := by
    have := Real.pi_pos; simp only [coupling, Unification.Jacobson.newtonG]; positivity
  have hw : 0 ≤ B.remainder u + B.corr u :=
    add_nonneg (B.remainder_nonneg u) (SectorBall.corr_nonneg_all _ u)
  have hS : B.deltaS_links u / B.η = -(coupling B * B.deltaK u) +
      B.η⁻¹ * (B.remainder u + B.corr u) := by
    have e1 := B.balance_corr u
    have e2 := B.matter_first_law u
    have : B.deltaS_links u = -(2 * Real.pi / B.ħ * B.deltaK u) + (B.remainder u + B.corr u) := by
      linarith
    rw [this, coupling, Unification.Jacobson.newtonG]; field_simp; ring
  set D := polyArea (R / 6) r - polyArea K' r'
  have hgeo : |D + co B * (R / 2 - 3 * K')| ≤ 9 / 2 * (((R / 6) ^ 2 + K' ^ 2) * B.ℓ ^ 2) * co B := by
    have e : 9 / 2 * (((R / 6) ^ 2 + K' ^ 2) * B.ℓ ^ 2) * co B =
        6 * Real.pi / 5 * ((R / 6) ^ 2 * B.ℓ ^ 6) + 6 * Real.pi / 5 * (K' ^ 2 * B.ℓ ^ 6) := by
      rw [show co B = _ from Unification.Geometry.SmallBall.areaDeficitCoefficient_four _]; ring
    rw [e]
    rw [abs_le] at *
    constructor <;> nlinarith [g1.1, g1.2, g2.1, g2.2]
  have key : (R / 2 - 3 * K' - coupling B * q) * co B =
      (D + co B * (R / 2 - 3 * K')) + (B.deltaS_links u / B.η - D) -
        B.η⁻¹ * (B.remainder u + B.corr u) + coupling B * (B.deltaK u - co B * q) := by
    rw [hS]; ring
  have hq : |B.deltaK u - co B * q| = |B.deltaK u / co B - q| * co B := by
    rw [← abs_of_pos hc, ← abs_mul, abs_of_pos hc]; congr 1; field_simp
  have : |R / 2 - 3 * K' - coupling B * q| * co B ≤ slack B (R / 6) K' τ q u * co B := by
    rw [← abs_of_pos hc, ← abs_mul, abs_of_pos hc, key]
    calc _ ≤ |D + co B * (R / 2 - 3 * K')| + |B.deltaS_links u / B.η - D| +
          B.η⁻¹ * (B.remainder u + B.corr u) + coupling B * |B.deltaK u - co B * q| := by
          refine (abs_add_le _ _).trans (add_le_add ((abs_sub _ _).trans (add_le_add (abs_add_le _ _) ?_)) ?_)
          · rw [abs_of_nonneg (mul_nonneg (inv_nonneg.mpr hη.le) hw)]
          · rw [abs_mul, abs_of_pos hα]
      _ ≤ 9 / 2 * (((R / 6) ^ 2 + K' ^ 2) * B.ℓ ^ 2) * co B + τ +
          B.η⁻¹ * (B.remainder u + B.corr u) + coupling B * (|B.deltaK u / co B - q| * co B) := by
          rw [hq]; gcongr
      _ = _ := by rw [slack]; field_simp; ring
  exact le_of_mul_le_mul_right this hc

/-- **The whole tensor from one cut and ten frames.** Let `G` be the Einstein tensor of a curvature
`P` at the point. If in each of the ten `probes` the ball is small, `LossIsArea` holds for the
frame's slice and the slack is at most `ε`, then every entry of `G + (3K' + 8πG_N X) η − 8πG_N T` is
at most `8ε`, where `8πG_N` is `coupling`. -/
theorem einstein_within_window (P : PointCurvature 4) (hG : B.einstein = P.einstein) {K' τ ε : ℝ}
    (hK' : 16 * |K'| * B.ℓ ^ 2 ≤ 1)
    (hR : ∀ u ∈ probes, 16 * |sliceScalar P u / 6| * B.ℓ ^ 2 ≤ 1)
    (hc : ∀ u ∈ probes, LossIsArea B (sliceScalar P u) K' τ u)
    (hε : ∀ u ∈ probes, slack B (sliceScalar P u / 6) K' τ (u ⬝ᵥ (B.stress *ᵥ u) + B.X) u ≤ ε) :
    ∀ a b, |(B.einstein + (3 * K' + coupling B * B.X) • minkowskiMatrix 4 -
      coupling B • B.stress) a b| ≤ 8 * ε := by
  apply entries_of_probes
  · rw [Matrix.IsSymm, Matrix.transpose_sub, Matrix.transpose_add, Matrix.transpose_smul,
      Matrix.transpose_smul, B.einstein_symm.eq, B.stress_symm.eq, (minkowskiMatrix_isSymm 4).eq]
  intro u hu
  have hr := probes_rest u hu
  have hf := frame_equation B (q := u ⬝ᵥ (B.stress *ᵥ u) + B.X) (hR u hu) hK' (hc u hu)
  have e : u ⬝ᵥ ((B.einstein + (3 * K' + coupling B * B.X) • minkowskiMatrix 4 -
      coupling B • B.stress) *ᵥ u) =
      sliceScalar P u / 2 - 3 * K' - coupling B * (u ⬝ᵥ (B.stress *ᵥ u) + B.X) := by
    rw [Matrix.sub_mulVec, Matrix.add_mulVec, dotProduct_sub, dotProduct_add, Matrix.smul_mulVec,
      Matrix.smul_mulVec, dotProduct_smul, dotProduct_smul, restFrame_norm hr, smul_eq_mul,
      smul_eq_mul, gauss_scalar P hr.1, hG]
    ring
  rw [e]
  exact hf.trans (hε u hu)

/-- **The Hamiltonian constraint from links**, at a point of a conformally flat static slice. The
link count there gives the conformal factor, and the slice's scalar curvature is
`2 · 8πG ρ + 2 (3K' + 8πG X)` to within twice the slack, `ρ` the energy density in the static frame.
-/
theorem hamiltonian_from_links {P : Type*} [Preorder P] {U V : Scalar (3 + 1)}
    (Lk : LinkCurvature.ConformalLinks P U V) (hV : D 0 V = 0) {T : Tensor (3 + 1)}
    {p : Vec (3 + 1)} {K' τ : ℝ} (hT : B.stress = frameT U V T p)
    (hK : 16 * |StaticConformal.scalarH V p / 6| * B.ℓ ^ 2 ≤ 1) (hK' : 16 * |K'| * B.ℓ ^ 2 ≤ 1)
    (h : LossIsArea B (StaticConformal.scalarH V p) K' τ (Unification.Jacobson.basisVec 0)) :
    ev p V = Real.log (LinkCrofton.linkCount (Lk.μ p) LinkCrofton.e₀) / 2 ∧
      |ev p (scalarCurvature (StaticConformal.confStatic 0 V)) -
          2 * coupling B * StaticConformal.rho U T p - 2 * (3 * K' + coupling B * B.X)| ≤
        2 * slack B (StaticConformal.scalarH V p / 6) K' τ (StaticConformal.rho U T p + B.X)
          (Unification.Jacobson.basisVec 0) := by
  refine ⟨Lk.V_of_links p, ?_⟩
  have hb := frame_equation B (q := StaticConformal.rho U T p + B.X) hK hK' h
  rw [← StaticConformal.scalarH_eq hV]
  have e : StaticConformal.scalarH V p - 2 * coupling B * StaticConformal.rho U T p -
      2 * (3 * K' + coupling B * B.X) =
      2 * (StaticConformal.scalarH V p / 2 - 3 * K' -
        coupling B * (StaticConformal.rho U T p + B.X)) := by ring
  rw [e, abs_mul, abs_two]
  linarith

end
end Unification.RegistrationCore.Whole
