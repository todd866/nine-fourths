import Unification.RegistrationHeat.FoldedWhole
import Unification.RegistrationHeat.BoostedDeficit

/-!
# A folded whole whose links are read off a geometry (section AU)

Section AU of `docs/REGISTRATION_HEAT.md`. Rung: the whole, stated as the limit of a sequence of
finite cuts (`ExchangeBall`s on finite types), as in `FoldedWhole`; the geometry at one point
(`PointCurvature 4`). No finite cut is asked to carry the commitment; where a finite cut fails, the
failure is proved as a theorem.

**DRAFT COMMITMENT (lead)**, as in section AS, geometric face only, stated in the limit.

AS's inhabitant `matterWhole` chose each frame's link graph to fit the deficit formula. Here every
cut's link count in frame `u` is read off `u`'s own slice (AN's `SliceCountedIn`), and the matter's
moves are states.

**§1. Counted from the geometry.** `counted_of_slices` (THEOREM): cuts at a point of curvature `P`,
reference `λ = 3K'`, ball radii `ℓ_n → 0` and link tolerances with `τ_n/coef_n → 0` (with `τ_n = a_n`
this is `a_n = o(ℓ_n⁴)`: more links per ball as the ball shrinks). If for every rest frame `u`, for
all large `n`, cut `n`'s links count the fixed-volume sphere of `u`'s slice to within `τ_n`, and the
reference's count the slice `K'`, then `counted` holds. The hypothesis is frame by frame and
eventual: each fixed frame enters cut `n`'s window `16|R_u/6|ℓ_n² ≤ 1` once `ℓ_n` is small, while
no single cut reaches every frame (`slice_window_bounded_iff`, `FoldedWhole.no_cut_counted`).

**§2. Locks.** `locks_iff` (THEOREM): given `counted` and `BallModularEnergy`, `locks` holds in frame
`u` exactly when the cuts' cosmological values `λ_n + 8πG X_n` tend to `(G − 8πG T)(u, u)`. The whole
move `ε = 1` of a frame: `finiteMatter = S(fam u 1) − S(ρ)`, `remainder = (2π/ħ) δK − finiteMatter`,
and `finite_defect_eq` (identity): the whole move's defect is `defect − remainder`. For AS's
two-level matter, `twoRemainder_bounds` (THEOREM): for a move by `|t| ≤ qm` the remainder is the
relative entropy of the weights, `Σ σ_c (log σ_c − log p_c)`, and `0 ≤ D ≤ t²(1/p₀ + 1/p₁)`:
second order.

**§3. The Einstein static universe** (`geometricWhole`, THEOREM-by-construction). `G` the static
round slice's Einstein tensor at a point (`k = 1/a²`; `geometricWhole_is_esu`: the library's
`frameEin` of `esuV a`), `T` dust at rest with `ρ₀ = 1/(πa²)` (the library's `esuT a ρ₀`),
`ħ = η = 1` (`8πG_N = 2π`). Cut `n`: radius `ℓ_n = min(a/4, 1/2)/(n + 1)`, links of entanglement and
area `a_n = ℓ_n⁵` (a biased pair with `H(p_n) = a_n`, `exists_bias`); reference the round slice
(`λ = 3k`) holding the dust at rest (`X = −ρ₀`). In every frame `u` inside the cut's window the ball
cuts `round(polyArea(R_u/6, r_u)/a_n)` links, `r_u` the fixed-volume radius of `u`'s slice
(`esuCut_slice`: `SliceCountedIn` with `τ = a_n`); the reference cuts the round slice's sphere
(`esuCut_reference`). Then `esu_counted` (from §1), `esu_locks` (from `locks_iff`: every frame's
value and every cut's cosmological value are `1/a²`, `esu_frame_value`, `esuCut_lam`), and
`geometricWhole_einstein` (THEOREM, through `FoldedWhole.einstein`): `G + Λ g = 8πG T` with
`λ_n + 8πG X_n → Λ` and **`Λ = 1/a²`**.

Matter moves as states: `esu_realised` (THEOREM): in every frame, for all large `n`, the charge
asked, `coef_n (T(u,u) + X)`, is within the two-level sector's room and the move `ε = 1` is the
state `ρ + δ u`. `esu_remainder` (THEOREM): `0 ≤ D_n(u)` and `D_n(u)/coef_n → 0`;
`esu_locks_finite` (THEOREM): `locks` holds for the whole moves, not only first order. One fixed
two-level matter sector suffices for every fixed frame because the charge asked shrinks with
`coef_n`; truncations growing with `n` are not needed for this.

**§4. What each cut cannot do.** `no_cut_realises` (THEOREM, any `FoldedWhole` with `T` not a
multiple of `g`): no cut's finite matter sector reaches every frame's charge with a state (from AD's
`finite_charge_forces_vacuum`); `geometricWhole_no_cut_counted`: no cut satisfies `LinkDeficit τ`.
The realised moves and the slice counts are frame by frame, as the commitment is.

**CHOICES in the construction** (stated, not derived): outside cut `n`'s window the cut is given no
fixed-volume sphere (`fixedRadius = 0`) and its ball cuts no links in that frame; the radii `ℓ_n`, the
link areas `a_n = ℓ_n⁵`, `ħ = η = 1`, the two-level matter at `β = 2π`, and the direction
`δm(coef_n (T(u,u) + X))` built to carry the charge `BallModularEnergy` asks for.

**What this shows and does not.** The geometry (the Einstein static universe, its dust and `Λ`) is
given, not derived: this is a consistency result, a model of the whole's commitment by cuts whose
links are read off one geometry. It does not derive the geometry from the exchange.
-/

namespace Unification.RegistrationCore.GeometricWhole

open MeasurementAsErasure Matrix Filter Topology
open Unification.Geometry
open Unification.Geometry.GaussPoint
open Unification.Geometry.NormalJet (polyVolume polyArea poly_deficit_bound polyArea_zero
  polyVolume_zero exists_poly_fixed_volume)
open Unification.Geometry.SmallBall
open Unification.RegistrationCore.CutEquilibrium
open Unification.RegistrationCore.BoostedDeficit
open Unification.RegistrationCore.FoldCommitment
open Unification.EntanglementEquilibrium
open Unification.Jacobson (minkowskiMatrix minkowskiForm basisVec)

noncomputable section

/-! ## §1. Counted from the geometry -/

section Counted

variable {V L S ι : ℕ → Type*} [∀ n, DecidableEq (V n)] [∀ n, Fintype (L n)]
  [∀ n, DecidableEq (L n)] [∀ n, Fintype (S n)] [∀ n, DecidableEq (S n)] [∀ n, Fintype (ι n)]
  [∀ n, DecidableEq (ι n)]

/-- **THEOREM** (the tolerance per coefficient). `tol(K, K', τ, ℓ)/coef(ℓ) =
2τ/coef + (9/2)(K² + K'²)ℓ²`. -/
theorem tol_div_coef (K K' τ : ℝ) {ℓ : ℝ} (hℓ : 0 < ℓ) :
    ExchangeBall.tol K K' τ ℓ / areaDeficitCoefficient 4 ℓ =
      2 * (τ / areaDeficitCoefficient 4 ℓ) + 9 / 2 * ((K ^ 2 + K' ^ 2) * ℓ ^ 2) := by
  rw [ExchangeBall.tol, areaDeficitCoefficient_four]
  have := Real.pi_pos
  field_simp
  ring

/-- **THEOREM** (`counted` from the geometry). A sequence of cuts at a point of curvature `P`
(`einstein = P.einstein` for every cut), each with reference curvature `λ = 3K'` for one `K'`, with
ball radii `ℓ_n → 0` and link tolerances `τ_n` with `τ_n/coef_n → 0` (more links per ball as it
shrinks: with `τ_n = a_n`, `a_n = o(ℓ_n⁴)`). Suppose that in every rest frame `u`, for all large `n`,
cut `n`'s links count the sphere of `u`'s own slice (`SliceCountedIn`, `R_u = sliceScalar P u`)
to within `τ_n`, and for all large `n` the reference's links count the slice `K'`. Then `counted`:
in every rest frame `misfit_n(u)/coef_n → 0`.

The hypothesis on the slice is frame by frame and eventual: a fixed cut is not asked to count the
slice of every frame (for `G` not a multiple of `g` none can, `FoldedWhole.no_cut_counted`). -/
theorem counted_of_slices (P : PointCurvature 4) (K' : ℝ)
    (B : ∀ n, ExchangeBall 4 (V n) (L n) (S n) (ι n))
    (hG : ∀ n, (B n).einstein = P.einstein) (hlam : ∀ n, (B n).referenceCurvature = 3 * K')
    (τ : ℕ → ℝ) (hℓ : Tendsto (fun n => (B n).ℓ) atTop (𝓝 0))
    (hτ : Tendsto (fun n => τ n / coef (B n)) atTop (𝓝 0))
    (hc : ∀ u, IsRestFrame u → ∀ᶠ n in atTop, SliceCountedIn (B n) (sliceScalar P u) (τ n) u)
    (h0 : ∀ᶠ n in atTop, (B n).ReferenceCounted K' (τ n)) :
    ∀ u, IsRestFrame u → Tendsto (fun n => misfit (B n) u / coef (B n)) atTop (𝓝 0) := by
  intro u hu
  set R := sliceScalar P u
  -- the window holds eventually because `ℓ_n → 0`
  have hsq : Tendsto (fun n => (B n).ℓ ^ 2) atTop (𝓝 0) := by simpa using hℓ.pow 2
  have hwin : ∀ c : ℝ, ∀ᶠ n in atTop, 16 * |c| * (B n).ℓ ^ 2 ≤ 1 := by
    intro c
    have : Tendsto (fun n => 16 * |c| * (B n).ℓ ^ 2) atTop (𝓝 0) := by
      simpa using hsq.const_mul (16 * |c|)
    exact this.eventually (ge_mem_nhds (by norm_num))
  -- the bound tends to zero
  have hb : Tendsto (fun n => 2 * (τ n / coef (B n)) +
      9 / 2 * (((R / 6) ^ 2 + K' ^ 2) * (B n).ℓ ^ 2)) atTop (𝓝 0) := by
    simpa using (hτ.const_mul 2).add (hsq.const_mul ((R / 6) ^ 2 + K' ^ 2) |>.const_mul (9 / 2))
  refine squeeze_zero_norm' ?_ hb
  filter_upwards [hwin (R / 6), hwin K', hc u hu, h0] with n hK hK' hcn h0n
  have hcoef : 0 < coef (B n) := areaDeficitCoefficient_pos (by norm_num) (B n).ℓ_pos
  have hD := slice_deficit_in_frame (B n) hK hK' hcn h0n
  have hq : (B n).curvQuad u = R / 2 - 3 * K' := by
    rw [curvQuad_rest (B n) (hlam n) hu, hG n, show R = sliceScalar P u from rfl, gauss_scalar P hu.1]
    ring
  rw [Real.norm_eq_abs, abs_div, abs_of_pos hcoef, misfit, hq]
  have := div_le_div_of_nonneg_right hD hcoef.le
  rw [tol_div_coef _ _ _ (B n).ℓ_pos] at this
  exact this

end Counted

/-! ## §2. Locks: the exact condition, and the matter moves realised as states -/

section Locks

variable {d : ℕ} {V L S ι : ℕ → Type*} [∀ n, DecidableEq (V n)] [∀ n, Fintype (L n)]
  [∀ n, DecidableEq (L n)] [∀ n, Fintype (S n)] [∀ n, DecidableEq (S n)] [∀ n, Fintype (ι n)]
  [∀ n, DecidableEq (ι n)]

/-- **THEOREM** (`locks`, exactly). For cuts sharing `G`, `T`, `ħ`, `η`, each with
`BallModularEnergy`, and satisfying `counted`: `locks` holds in a rest frame `u` exactly when the cuts'
cosmological values `λ_n + 8πG X_n` tend to `(G − 8πG T)(u, u)`. The condition is on the geometry
and the cuts' reference values only: given `counted`, the first-order matter entropy adds nothing
`BallModularEnergy` has not already fixed. -/
theorem locks_iff (hd : 2 ≤ d) (B : ∀ n, ExchangeBall d (V n) (L n) (S n) (ι n))
    (G T : Matrix (Fin d) (Fin d) ℝ) (ħ η : ℝ) (hG : ∀ n, (B n).einstein = G)
    (hT : ∀ n, (B n).stress = T) (hħ : ∀ n, (B n).ħ = ħ) (hη : ∀ n, (B n).η = η)
    (hK : ∀ n, (B n).BallModularEnergy) {u : Fin d → ℝ} (hu : IsRestFrame u)
    (hc : Tendsto (fun n => misfit (B n) u / coef (B n)) atTop (𝓝 0)) :
    Tendsto (fun n => defect (B n) u / coef (B n)) atTop (𝓝 0) ↔
      Tendsto (fun n => (B n).referenceCurvature + 8 * Real.pi *
          Unification.Jacobson.newtonG ħ η * (B n).X) atTop
        (𝓝 (u ⬝ᵥ ((G - (8 * Real.pi * Unification.Jacobson.newtonG ħ η) • T) *ᵥ u))) := by
  set α := 8 * Real.pi * Unification.Jacobson.newtonG ħ η
  set F := u ⬝ᵥ ((G - α • T) *ᵥ u)
  have hη0 : 0 < η := hη 0 ▸ (B 0).η_pos
  -- the frame identity, rearranged
  have e : ∀ n, defect (B n) u / coef (B n) = η * (misfit (B n) u / coef (B n)) +
      η * (((B n).referenceCurvature + α * (B n).X) - F) := by
    intro n
    have h := frame_identity (B n) hd (hK n) hu
    have hcoef : 0 < coef (B n) := areaDeficitCoefficient_pos hd (B n).ℓ_pos
    have hc' : coupling (B n) = α := by simp only [coupling, hħ n, hη n, α]
    rw [hG n, hT n, hc', hη n] at h
    have : defect (B n) u / (η * coef (B n)) = defect (B n) u / coef (B n) / η := by
      rw [div_div, mul_comm]
    rw [this] at h
    have h3 : defect (B n) u / coef (B n) / η = misfit (B n) u / coef (B n) - (F -
        ((B n).referenceCurvature + α * (B n).X)) := by simp only [F]; linarith
    calc defect (B n) u / coef (B n) = η * (defect (B n) u / coef (B n) / η) := by
          field_simp
      _ = _ := by rw [h3]; ring
  simp_rw [e]
  constructor
  · intro h
    have h1 : Tendsto (fun n => ((B n).referenceCurvature + α * (B n).X) - F) atTop (𝓝 0) := by
      have := (h.sub (hc.const_mul η)).div_const η
      simp only [add_sub_cancel_left, mul_zero, sub_zero, zero_div] at this
      refine this.congr fun n => ?_
      field_simp
    simpa using h1.add_const F
  · intro h
    have h1 : Tendsto (fun n => ((B n).referenceCurvature + α * (B n).X) - F) atTop (𝓝 0) := by
      simpa using h.sub_const F
    simpa using (hc.const_mul η).add (h1.const_mul η)

/-- The entropy change of a cut's matter under the whole move `ε = 1` of frame `u`, rather than its
first-order rate: `S(fam u 1) − S(ρ)`. -/
def finiteMatter {d : ℕ} {V L S ι : Type*} [DecidableEq V] [Fintype L] [DecidableEq L] [Fintype S]
    [DecidableEq S] [Fintype ι] [DecidableEq ι] (B : ExchangeBall d V L S ι) (u : Fin d → ℝ) : ℝ :=
  vonNeumannEntropy (B.fam u 1) - vonNeumannEntropy B.ρ

/-- The remainder of the whole move: what the first law predicts, `(2π/ħ) δK`, less the entropy the
matter actually gains, `S(fam u 1) − S(ρ)`. -/
def remainder {d : ℕ} {V L S ι : Type*} [DecidableEq V] [Fintype L] [DecidableEq L] [Fintype S]
    [DecidableEq S] [Fintype ι] [DecidableEq ι] (B : ExchangeBall d V L S ι) (u : Fin d → ℝ) : ℝ :=
  2 * Real.pi / B.ħ * B.deltaK u - finiteMatter B u

/-- **THEOREM** (the whole move's defect). `δS_area + (S(fam u 1) − S(ρ)) = defect u − remainder u`:
an identity from `deltaS_matter_eq`. -/
theorem finite_defect_eq {d : ℕ} {V L S ι : Type*} [DecidableEq V] [Fintype L] [DecidableEq L]
    [Fintype S] [DecidableEq S] [Fintype ι] [DecidableEq ι] (B : ExchangeBall d V L S ι)
    (u : Fin d → ℝ) :
    B.deltaS_area u + finiteMatter B u = defect B u - remainder B u := by
  rw [defect, remainder, B.deltaS_matter_eq]; ring

end Locks

section TwoLevel

open Unification.RegistrationCore.FoldThermo (gibbs prob prob_pos sum_prob weight partition
  partition_pos)

/-- The reference weights of the two-level matter, `p₀ = 1/(1 + e^{−2π})`, `p₁ = e^{−2π}/(1 + e^{−2π})`. -/
abbrev pr (c : Fin 2) : ℝ := prob matterE (2 * Real.pi * 1 / 1) c

theorem pr_pos (c : Fin 2) : 0 < pr c := prob_pos _ _ c

theorem pr_sum : pr 0 + pr 1 = 1 := by
  have h := sum_prob matterE (2 * Real.pi * 1 / 1); rwa [Fin.sum_univ_two] at h

/-- **THEOREM**. `log p₁ − log p₀ = −2π`: the weights are Gibbs at `β = 2π` for energies `0, 1`. -/
theorem log_pr : Real.log (pr 1) - Real.log (pr 0) = -(2 * Real.pi) := by
  simp only [pr, prob, weight]
  have hZ := partition_pos matterE (2 * Real.pi * 1 / 1)
  rw [Real.log_div (Real.exp_pos _).ne' hZ.ne', Real.log_div (Real.exp_pos _).ne' hZ.ne',
    Real.log_exp, Real.log_exp]
  simp [matterE]

theorem two_qm_le (c : Fin 2) : 2 * qm ≤ pr c := by
  unfold qm; fin_cases c
  · simp only [Fin.zero_eta]; linarith [min_le_left (pr 0) (pr 1)]
  · simp only [Fin.mk_one]; linarith [min_le_right (pr 0) (pr 1)]

/-- **THEOREM** (one term of the relative entropy). For `σ, p > 0`:
`σ − p ≤ σ (log σ − log p) ≤ σ (σ − p)/p`. -/
theorem kl_term {σ p : ℝ} (hσ : 0 < σ) (hp : 0 < p) :
    σ - p ≤ σ * (Real.log σ - Real.log p) ∧ σ * (Real.log σ - Real.log p) ≤ σ * (σ - p) / p := by
  constructor
  · have h := Real.log_le_sub_one_of_pos (div_pos hp hσ)
    rw [Real.log_div hp.ne' hσ.ne'] at h
    have := mul_le_mul_of_nonneg_left h hσ.le
    have e : σ * (p / σ - 1) = p - σ := by field_simp
    linarith
  · have h := Real.log_le_sub_one_of_pos (div_pos hσ hp)
    rw [Real.log_div hσ.ne' hp.ne'] at h
    have := mul_le_mul_of_nonneg_left h hσ.le
    have e : σ * (σ / p - 1) = σ * (σ - p) / p := by field_simp
    linarith

theorem famM_one_mat {t : ℝ} (ht : |t| ≤ qm) :
    (famM t 1).mat = diagonal fun c => ((pr c + (if c = 0 then -t else t) : ℝ) : ℂ) := by
  have hs : clampStep (1 * t) = t := by
    rw [one_mul]; unfold clampStep
    rw [min_eq_left (abs_le.mp ht).2, max_eq_left (abs_le.mp ht).1]
  simp only [famM, hs]

/-- **THEOREM** (the whole move is a state). For `|t| ≤ qm` the move `famM t` reaches
`ρm + δm t` at `ε = 1`. -/
theorem famM_one {t : ℝ} (ht : |t| ≤ qm) : (famM t 1).mat = ρm.mat + δm t := by
  rw [famM_one_mat ht]
  ext i j
  simp only [ρm, FoldThermo.gibbs, δm, Matrix.add_apply, diagonal_apply]
  by_cases h : i = j
  · subst h; fin_cases i <;> simp [pr]
  · simp [h]

/-- The two-level remainder of a move by `t`: `2π t − (S(ρm + δm t) − S(ρm))`. -/
def twoRemainder (t : ℝ) : ℝ := 2 * Real.pi * t - (vonNeumannEntropy (famM t 1) - vonNeumannEntropy ρm)

/-- **THEOREM** (the remainder is the relative entropy of the weights, and second order). For
`|t| ≤ qm`: `twoRemainder t = Σ_c σ_c (log σ_c − log p_c)` with `σ = (p₀ − t, p₁ + t)`, and
`0 ≤ twoRemainder t ≤ t² (1/p₀ + 1/p₁)`. -/
theorem twoRemainder_bounds {t : ℝ} (ht : |t| ≤ qm) :
    twoRemainder t = (pr 0 - t) * (Real.log (pr 0 - t) - Real.log (pr 0)) +
        (pr 1 + t) * (Real.log (pr 1 + t) - Real.log (pr 1)) ∧
      0 ≤ twoRemainder t ∧ twoRemainder t ≤ t ^ 2 * (1 / pr 0 + 1 / pr 1) := by
  have h2 := two_qm_le 0
  have h3 := two_qm_le 1
  have hq := qm_pos
  have ha := abs_le.mp ht
  have hσ0 : 0 < pr 0 - t := by linarith
  have hσ1 : 0 < pr 1 + t := by linarith
  have hS : vonNeumannEntropy (famM t 1) =
      Real.negMulLog (pr 0 - t) + Real.negMulLog (pr 1 + t) := by
    rw [Unification.EntanglementSharedStructure.vonNeumannEntropy_diagonal _ _ (famM_one_mat ht),
      Fin.sum_univ_two]
    simp; ring_nf
  have hS0 : vonNeumannEntropy ρm = Real.negMulLog (pr 0) + Real.negMulLog (pr 1) := by
    rw [Unification.EntanglementSharedStructure.vonNeumannEntropy_diagonal ρm pr rfl,
      Fin.sum_univ_two]
  have hl := log_pr
  have hsum := pr_sum
  have e : twoRemainder t = (pr 0 - t) * (Real.log (pr 0 - t) - Real.log (pr 0)) +
      (pr 1 + t) * (Real.log (pr 1 + t) - Real.log (pr 1)) := by
    rw [twoRemainder, hS, hS0]
    simp only [Real.negMulLog]
    have : Real.log (pr 1) = Real.log (pr 0) - 2 * Real.pi := by linarith
    rw [this]
    have hp1 : pr 1 = 1 - pr 0 := by linarith
    rw [hp1]
    ring
  obtain ⟨l0, u0⟩ := kl_term hσ0 (pr_pos 0)
  obtain ⟨l1, u1⟩ := kl_term hσ1 (pr_pos 1)
  refine ⟨e, ?_, ?_⟩
  · rw [e]; linarith
  · rw [e]
    have e0 : (pr 0 - t) * (pr 0 - t - pr 0) / pr 0 = -t + t ^ 2 / pr 0 := by
      field_simp [(pr_pos 0).ne']; ring
    have e1 : (pr 1 + t) * (pr 1 + t - pr 1) / pr 1 = t + t ^ 2 / pr 1 := by
      field_simp [(pr_pos 1).ne']; ring
    rw [e0] at u0; rw [e1] at u1
    have : t ^ 2 * (1 / pr 0 + 1 / pr 1) = t ^ 2 / pr 0 + t ^ 2 / pr 1 := by ring
    linarith

end TwoLevel

/-! ## §3. The Einstein static universe as a folded whole, its links read off its slices -/

section ESU

open Unification.RegistrationCore.FoldThermo (gibbs gibbs_faithful)
open Unification.Geometry.StaticConformal
open Unification.Geometry.StaticWitness
open Unification.Geometry.ConformalFRW (δ)
open Unification.RegistrationCore.UnboundedModes (gibbsBoost)
open Unification.RegistrationCore.LinkHamiltonian (frameEin frameT esuT)
open Unification.RegistrationCore.CutEntropy

/-! ### Helpers: radii, link areas, link counts -/

/-- **THEOREM**. Every value in `[0, ln 2]` is the binary entropy of some `p ∈ [0, 1/2]`. -/
theorem exists_bias {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ Real.log 2) :
    ∃ p, 0 ≤ p ∧ p ≤ 2⁻¹ ∧ Real.binEntropy p = x := by
  obtain ⟨p, hp, hv⟩ := intermediate_value_Icc (by norm_num : (0 : ℝ) ≤ 2⁻¹)
    Real.binEntropy_continuous.continuousOn
    (show x ∈ Set.Icc (Real.binEntropy 0) (Real.binEntropy 2⁻¹) by
      rw [Real.binEntropy_zero, Real.binEntropy_two_inv]; exact ⟨h0, h1⟩)
  exact ⟨p, hp.1, hp.2, hv⟩

/-- A radius `r ∈ [0, 2ℓ]` whose second-order ball in a slice with `R/6 = K` has the flat volume,
when `16|K|ℓ² ≤ 1` (`NormalJet.exists_poly_fixed_volume`); `0` outside that window. -/
def fixedRadius (K ℓ : ℝ) : ℝ :=
  if h : 0 < ℓ ∧ 16 * |K| * ℓ ^ 2 ≤ 1 then Classical.choose (exists_poly_fixed_volume h.1 h.2)
  else 0

theorem fixedRadius_spec {K ℓ : ℝ} (hℓ : 0 < ℓ) (hK : 16 * |K| * ℓ ^ 2 ≤ 1) :
    0 ≤ fixedRadius K ℓ ∧ fixedRadius K ℓ ≤ 2 * ℓ ∧
      polyVolume K (fixedRadius K ℓ) = polyVolume 0 ℓ := by
  unfold fixedRadius
  split_ifs with h
  · exact Classical.choose_spec (exists_poly_fixed_volume h.1 h.2)
  · exact absurd ⟨hℓ, hK⟩ h

/-- A radius whose geodesic ball in the slice of constant curvature `K'` has the flat volume
(`SmallBall.exists_fixed_volume`); `0` outside the window. -/
def refRadius (K' ℓ : ℝ) : ℝ :=
  if h : 0 < ℓ ∧ 16 * |K'| * ℓ ^ 2 ≤ 1 then Classical.choose (exists_fixed_volume h.1 h.2) else 0

theorem refRadius_spec {K' ℓ : ℝ} (hℓ : 0 < ℓ) (hK : 16 * |K'| * ℓ ^ 2 ≤ 1) :
    0 ≤ refRadius K' ℓ ∧ ballVolume K' (refRadius K' ℓ) = ballVolume 0 ℓ := by
  unfold refRadius
  split_ifs with h
  · exact Classical.choose_spec (exists_fixed_volume h.1 h.2)
  · exact absurd ⟨hℓ, hK⟩ h

/-- The number of links whose area `a` each best matches the area `x`, capped at `N`. -/
def linkCount (N : ℕ) (a x : ℝ) : ℕ := min N (round (x / a)).toNat

/-- **THEOREM** (the count is the area over `a`, rounded). If `0 ≤ x` and `x/a + 1 ≤ N`, the cap is
inactive and `|a · count − x| ≤ a/2`. -/
theorem linkCount_spec {N : ℕ} {a x : ℝ} (ha : 0 < a) (hx : 0 ≤ x) (hN : x / a + 1 ≤ N) :
    linkCount N a x ≤ N ∧ |a * (linkCount N a x : ℝ) - x| ≤ a / 2 := by
  have hr := abs_sub_round (x / a)
  have hxa : 0 ≤ x / a := div_nonneg hx ha.le
  have hr0 : (0 : ℤ) ≤ round (x / a) := by
    have : (-1 : ℝ) < round (x / a) := by
      have := (abs_le.mp (abs_sub_comm (x / a) _ ▸ hr)).1; linarith
    have : (-1 : ℤ) < round (x / a) := by exact_mod_cast this
    omega
  have hrN : round (x / a) ≤ (N : ℤ) := by
    have : (round (x / a) : ℝ) ≤ N := by
      have := (abs_le.mp (abs_sub_comm (x / a) _ ▸ hr)).2; linarith
    exact_mod_cast this
  have hc : (linkCount N a x : ℤ) = round (x / a) := by
    rw [linkCount]
    have : (round (x / a)).toNat ≤ N := by omega
    rw [min_eq_right this]; exact Int.toNat_of_nonneg hr0
  refine ⟨min_le_left _ _, ?_⟩
  have hc' : (linkCount N a x : ℝ) = (round (x / a) : ℝ) := by exact_mod_cast hc
  rw [hc']
  have e : a * (round (x / a) : ℝ) - x = a * ((round (x / a) : ℝ) - x / a) := by
    field_simp
  rw [e, abs_mul, abs_of_pos ha, abs_sub_comm]
  calc a * |x / a - round (x / a)| ≤ a * (1 / 2) := by gcongr
    _ = a / 2 := by ring

/-- **THEOREM** (the second-order area is small and positive in the window). For `0 ≤ r ≤ 2ℓ`,
`16|K|ℓ² ≤ 1`: `0 ≤ polyArea K r ≤ 60 ℓ²`. -/
theorem polyArea_bounds {K ℓ r : ℝ} (hK : 16 * |K| * ℓ ^ 2 ≤ 1) (hr : 0 ≤ r) (hr2 : r ≤ 2 * ℓ) :
    0 ≤ polyArea K r ∧ polyArea K r ≤ 60 * ℓ ^ 2 := by
  have hr4 : r ^ 2 ≤ 4 * ℓ ^ 2 := by nlinarith
  have hw : |K * r ^ 2| ≤ 1 / 4 := by
    rw [abs_mul, abs_of_nonneg (sq_nonneg r)]
    have : |K| * r ^ 2 ≤ |K| * (4 * ℓ ^ 2) := mul_le_mul_of_nonneg_left hr4 (abs_nonneg K)
    linarith
  have hw' := abs_le.mp hw
  have e : polyArea K r = 4 * Real.pi * (r ^ 2 * (1 - K * r ^ 2 / 3)) := by
    rw [polyArea]; ring
  have hπ := Real.pi_pos
  have hπ' := Real.pi_lt_d2
  have hr2' : 0 ≤ r ^ 2 := sq_nonneg r
  rw [e]
  constructor
  · have : 0 ≤ 1 - K * r ^ 2 / 3 := by linarith
    positivity
  · have h1 : r ^ 2 * (1 - K * r ^ 2 / 3) ≤ 4 * ℓ ^ 2 * (13 / 12) := by
      have : 1 - K * r ^ 2 / 3 ≤ 13 / 12 := by linarith
      calc r ^ 2 * (1 - K * r ^ 2 / 3) ≤ r ^ 2 * (13 / 12) := by gcongr
        _ ≤ 4 * ℓ ^ 2 * (13 / 12) := by gcongr
    have h2 : 0 ≤ r ^ 2 * (1 - K * r ^ 2 / 3) := by
      have : 0 ≤ 1 - K * r ^ 2 / 3 := by linarith
      positivity
    calc 4 * Real.pi * (r ^ 2 * (1 - K * r ^ 2 / 3)) ≤ 4 * 3.15 * (4 * ℓ ^ 2 * (13 / 12)) := by
          gcongr
      _ ≤ 60 * ℓ ^ 2 := by nlinarith [sq_nonneg ℓ]

/-! ### The cuts -/

variable {a : ℝ} (ha : 0 < a)

/-- The ball radius of cut `n`: `ℓ_n = min(a/4, 1/2)/(n + 1)`. -/
def ell (n : ℕ) : ℝ := min (a / 4) (1 / 2) / ((n : ℝ) + 1)

include ha in
theorem ell_pos (n : ℕ) : 0 < ell (a := a) n := by
  unfold ell; have : 0 < min (a / 4) (1 / 2) := lt_min (by linarith) (by norm_num)
  positivity

theorem ell_le (n : ℕ) : ell (a := a) n ≤ min (a / 4) (1 / 2) ∨ min (a / 4) (1 / 2) < 0 := by
  rcases le_or_gt 0 (min (a / 4) (1 / 2)) with h | h
  · left; unfold ell
    rw [div_le_iff₀ (by positivity)]
    have : (0 : ℝ) ≤ n := n.cast_nonneg
    nlinarith
  · right; exact h

include ha in
theorem ell_le_quarter (n : ℕ) : ell (a := a) n ≤ a / 4 ∧ ell (a := a) n ≤ 1 / 2 := by
  rcases ell_le (a := a) n with h | h
  · exact ⟨h.trans (min_le_left _ _), h.trans (min_le_right _ _)⟩
  · exact absurd h (not_lt.mpr (le_min (by linarith) (by norm_num)))

theorem ell_tendsto : Tendsto (ell (a := a)) atTop (𝓝 0) := by
  unfold ell
  exact tendsto_const_nhds.div_atTop
    (tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop)

/-- The area per link of cut `n`, `a_n = ℓ_n⁵`; also its link entanglement (`η = 1`). -/
def linkArea (n : ℕ) : ℝ := ell (a := a) n ^ 5

include ha in
theorem linkArea_pos (n : ℕ) : 0 < linkArea (a := a) n := pow_pos (ell_pos ha n) 5

include ha in
theorem linkArea_le_log2 (n : ℕ) : linkArea (a := a) n ≤ Real.log 2 := by
  have h := (ell_le_quarter ha n).2
  have h0 := (ell_pos ha n).le
  have : ell (a := a) n ^ 5 ≤ (1 / 2) ^ 5 := pow_le_pow_left₀ h0 h 5
  have := Real.log_two_gt_d9
  unfold linkArea; norm_num at *; linarith

/-- The link bias of cut `n`: `H(p_n) = a_n`. -/
def geoBias (n : ℕ) : ℝ :=
  Classical.choose (exists_bias (linkArea_pos ha n).le (linkArea_le_log2 ha n))

theorem geoBias_spec (n : ℕ) :
    0 ≤ geoBias ha n ∧ geoBias ha n ≤ 1 ∧ Real.binEntropy (geoBias ha n) = linkArea (a := a) n := by
  obtain ⟨h0, h1, h2⟩ := Classical.choose_spec (exists_bias (linkArea_pos ha n).le
    (linkArea_le_log2 ha n))
  exact ⟨h0, h1.trans (by norm_num), h2⟩

/-- The slice curvature of the static round 3-sphere of radius `a`: `k = 1/a²`. -/
abbrev kk (a : ℝ) : ℝ := 1 / a ^ 2

/-- The dust density `ρ₀ = 1/(π a²)`, so that `8πG ρ₀ = 2/a²` at `8πG = 2π`. -/
abbrev esuDensity (a : ℝ) : ℝ := 1 / (Real.pi * a ^ 2)

include ha in
theorem kk_window (n : ℕ) : 16 * |kk a| * ell (a := a) n ^ 2 ≤ 1 := by
  have h := (ell_le_quarter ha n).1
  have h0 := (ell_pos ha n).le
  rw [abs_of_pos (by positivity)]
  have : ell (a := a) n ^ 2 ≤ (a / 4) ^ 2 := pow_le_pow_left₀ h0 h 2
  calc 16 * (1 / a ^ 2) * ell (a := a) n ^ 2 ≤ 16 * (1 / a ^ 2) * (a / 4) ^ 2 := by gcongr
    _ = 1 := by field_simp; ring

/-- The reference radius of cut `n`: the round slice's ball with the flat volume. -/
def refR (n : ℕ) : ℝ := refRadius (kk a) (ell (a := a) n)

/-- The number of links of cut `n`: enough for every frame's slice sphere in the window and for the
reference sphere. -/
def numLinks (n : ℕ) : ℕ :=
  ⌈60 * ell (a := a) n ^ 2 / linkArea (a := a) n⌉₊ +
    ⌈sphereArea (kk a) (refR (a := a) n) / linkArea (a := a) n⌉₊ + 1

/-- The slice scalar curvature of frame `u`. -/
abbrev Rsl (a : ℝ) (u : Fin 4 → ℝ) : ℝ := sliceScalar (staticSphere (kk a)) u

/-- The number of links frame `u`'s ball cuts in cut `n`: the second-order area of the sphere of
`u`'s own slice with the flat volume, over the area per link, rounded. -/
def sliceCount (n : ℕ) (u : Fin 4 → ℝ) : ℕ :=
  linkCount (numLinks (a := a) n) (linkArea (a := a) n)
    (polyArea (Rsl a u / 6) (fixedRadius (Rsl a u / 6) (ell (a := a) n)))

/-- The number of links the reference ball cuts in cut `n`. -/
def refCountE (n : ℕ) : ℕ :=
  linkCount (numLinks (a := a) n) (linkArea (a := a) n) (sphereArea (kk a) (refR (a := a) n))

/-- The boost charge cut `n` is asked for in frame `u`: `coef_n (T(u,u) + X)`, `X = −ρ₀`. -/
def charge (n : ℕ) (u : Fin 4 → ℝ) : ℝ :=
  areaDeficitCoefficient 4 (ell (a := a) n) *
    (u ⬝ᵥ ((esuDensity a • dust 4) *ᵥ u) + -esuDensity a)

theorem staticSphere_symm (k : ℝ) : (staticSphere k).einstein.IsSymm := by
  rw [Matrix.IsSymm, staticSphere_einstein]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [sp, minkowskiMatrix, Matrix.transpose_apply]

/-- **Cut `n` of the Einstein static universe of radius `a`.** `G` the static round slice's Einstein
tensor at a point (`k = 1/a²`), `T` dust at rest of density `ρ₀ = 1/(πa²)`; `ħ = 1`; ball radius
`ℓ_n`; reference curvature `λ = 3k` (the reference is the static frame's own round slice) and
`X = −ρ₀` (the reference ball holds the dust at rest); links of entanglement and area `a_n = ℓ_n⁵`
(`η = 1`, `8πG_N = 2π`). In every frame `u` the ball cuts `sliceCount n u` links: the area of the
fixed-volume sphere of `u`'s own slice over `a_n`, rounded. The matter is a two-level system moved in
direction `δm (charge n u)`.

CHOICES. Outside cut `n`'s window (`16 |R_u/6| ℓ_n² > 1`) the construction supplies no
fixed-volume sphere (`fixedRadius = 0`) and the ball cuts no links: those frames are not read off
the slice by this cut, and need not be (every fixed frame enters the window for large `n`). The
two-level matter and its reference weight `β = 2π` are AS's; `ℓ_n` and `a_n = ℓ_n⁵` are chosen. -/
def esuCut (n : ℕ) : ExchangeBall 4 Bool (Fin (numLinks (a := a) n)) (Fin 2) (Fin 2) where
  einstein := (staticSphere (kk a)).einstein
  stress := esuDensity a • dust 4
  einstein_symm := staticSphere_symm _
  stress_symm := (dust_symm 4).smul _
  ħ := 1
  ħ_pos := one_pos
  ℓ := ell (a := a) n
  ℓ_pos := ell_pos ha n
  referenceCurvature := 3 * kk a
  X := -esuDensity a
  graph₀ := stairGraph _ (refCountE (a := a) n)
  graph := fun u => stairGraph _ (sliceCount (a := a) n u)
  ball₀ := {true}
  ball := fun _ => {true}
  ψ := fun _ => biasedLink (geoBias ha n)
  ψ_pure := fun _ => biasedLink_pure (geoBias_spec ha n).1 (geoBias_spec ha n).2.1
  E := linkArea (a := a) n
  E_pos := linkArea_pos ha n
  uniform := fun _ => by
    rw [biasedLink_entropy (geoBias_spec ha n).1 (geoBias_spec ha n).2.1, (geoBias_spec ha n).2.2]
  a := linkArea (a := a) n
  a_pos := linkArea_pos ha n
  ρ := ρm
  faithful := gibbs_faithful _ _
  modular := gibbsBoost matterE one_pos 1
  modular_ħ := rfl
  δ := fun u => δm (charge (a := a) n u)
  fam := fun u ε => famM (charge (a := a) n u) ε
  line := fun _ => famM_line _

theorem esuCut_η (n : ℕ) : (esuCut ha n).η = 1 := div_self (linkArea_pos ha n).ne'

theorem esuCut_energy (n : ℕ) : (esuCut ha n).BallModularEnergy := by
  intro u _
  simp only [ExchangeBall.deltaK, esuCut, deltaK_δm, charge]

theorem esuCut_coef (n : ℕ) : coef (esuCut ha n) = 4 * Real.pi * ell (a := a) n ^ 4 / 15 :=
  areaDeficitCoefficient_four _

theorem stair_area (m j : ℕ) (hj : j ≤ m) (a' : ℝ) :
    (stairGraph m j).area {true} a' = a' * j := by
  rw [ExchangeGraph.area, stair_card, min_eq_right hj]

/-- **THEOREM** (the reference counts the round slice). Every cut's reference ball cuts the area of
the geodesic sphere of the round slice `k = 1/a²` with the flat volume, over `a_n`, rounded:
`ReferenceCounted k a_n`. -/
theorem esuCut_reference (n : ℕ) : (esuCut ha n).ReferenceCounted (kk a) (linkArea (a := a) n) := by
  obtain ⟨hr0, hV⟩ := refRadius_spec (ell_pos ha n) (kk_window ha n)
  have hA : 0 ≤ sphereArea (kk a) (refR (a := a) n) := by
    rw [sphereArea]; have := Real.pi_pos; positivity
  have hapos := linkArea_pos ha n
  have hN : sphereArea (kk a) (refR (a := a) n) / linkArea (a := a) n + 1 ≤ numLinks (a := a) n := by
    rw [numLinks]; push_cast
    have := Nat.le_ceil (sphereArea (kk a) (refR (a := a) n) / linkArea (a := a) n)
    have : (0 : ℝ) ≤ ⌈60 * ell (a := a) n ^ 2 / linkArea (a := a) n⌉₊ := Nat.cast_nonneg _
    linarith
  obtain ⟨hle, hb⟩ := linkCount_spec hapos hA hN
  refine ⟨refR (a := a) n, hr0, hV, ?_⟩
  show |(stairGraph _ (refCountE (a := a) n)).area {true} (linkArea (a := a) n) - _| ≤ _
  rw [stair_area _ (refCountE (a := a) n) hle]
  exact hb.trans (by linarith)

/-- **THEOREM** (each frame's links count its own slice, in the cut's window). If
`16 |R_u/6| ℓ_n² ≤ 1`, cut `n`'s ball in frame `u` satisfies `SliceCountedIn` with `R = R_u` and
`τ = a_n`. -/
theorem esuCut_slice (n : ℕ) (u : Fin 4 → ℝ) (hK : 16 * |Rsl a u / 6| * ell (a := a) n ^ 2 ≤ 1) :
    SliceCountedIn (esuCut ha n) (Rsl a u) (linkArea (a := a) n) u := by
  obtain ⟨hr0, hr2, hV⟩ := fixedRadius_spec (ell_pos ha n) hK
  obtain ⟨hA0, hA1⟩ := polyArea_bounds hK hr0 hr2
  have hapos := linkArea_pos ha n
  have hN : polyArea (Rsl a u / 6) (fixedRadius (Rsl a u / 6) (ell (a := a) n)) /
      linkArea (a := a) n + 1 ≤ numLinks (a := a) n := by
    rw [numLinks]; push_cast
    have := Nat.le_ceil (60 * ell (a := a) n ^ 2 / linkArea (a := a) n)
    have : (0 : ℝ) ≤ ⌈sphereArea (kk a) (refR (a := a) n) / linkArea (a := a) n⌉₊ :=
      Nat.cast_nonneg _
    have : polyArea (Rsl a u / 6) (fixedRadius (Rsl a u / 6) (ell (a := a) n)) /
        linkArea (a := a) n ≤ 60 * ell (a := a) n ^ 2 / linkArea (a := a) n :=
      div_le_div_of_nonneg_right hA1 hapos.le
    linarith
  obtain ⟨hle, hb⟩ := linkCount_spec hapos hA0 hN
  refine ⟨_, hr0, hr2, hV, ?_⟩
  show |(stairGraph _ (sliceCount (a := a) n u)).area {true} (linkArea (a := a) n) - _| ≤ _
  rw [stair_area _ (sliceCount (a := a) n u) hle]
  exact hb.trans (by linarith)

/-- **THEOREM** (`counted`, with every link count read off a slice). In every rest frame,
`misfit_n(u)/coef_n → 0` for the Einstein static universe's cuts. From `counted_of_slices`:
`ℓ_n → 0`, `a_n/coef_n = 15ℓ_n/(4π) → 0`, every frame enters the window, the reference counts the
round slice. -/
theorem esu_counted : ∀ u, IsRestFrame u →
    Tendsto (fun n => misfit (esuCut ha n) u / coef (esuCut ha n)) atTop (𝓝 0) := by
  have hℓ : Tendsto (fun n => (esuCut ha n).ℓ) atTop (𝓝 0) := ell_tendsto
  refine counted_of_slices (staticSphere (kk a)) (kk a) (esuCut ha) (fun _ => rfl) (fun _ => rfl)
    (linkArea (a := a)) hℓ ?_ ?_ (Eventually.of_forall fun n => esuCut_reference ha n)
  · have e : ∀ n, linkArea (a := a) n / coef (esuCut ha n) = 15 / (4 * Real.pi) * ell (a := a) n := by
      intro n
      rw [esuCut_coef, linkArea]
      have := (ell_pos ha n).ne'
      field_simp
    simp_rw [e]
    simpa using (ell_tendsto (a := a)).const_mul (15 / (4 * Real.pi))
  · intro u _
    have hsq : Tendsto (fun n => 16 * |Rsl a u / 6| * ell (a := a) n ^ 2) atTop (𝓝 0) := by
      simpa using ((ell_tendsto (a := a)).pow 2).const_mul (16 * |Rsl a u / 6|)
    filter_upwards [hsq.eventually (ge_mem_nhds (by norm_num : (0 : ℝ) < 1))] with n hn
    exact esuCut_slice ha n u hn

include ha in
/-- **THEOREM** (the Einstein static universe's equation as a matrix identity). With `8πG = 2π`:
`G + (1/a²) g = 2π ρ₀ · dust`, `ρ₀ = 1/(πa²)`. -/
theorem esu_matrix :
    (staticSphere (kk a)).einstein + kk a • minkowskiMatrix 4 =
      (2 * Real.pi) • (esuDensity a • dust 4) := by
  rw [staticSphere_einstein]
  have hπ := Real.pi_pos.ne'
  have ha' := ha.ne'
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [sp, minkowskiMatrix, dust] <;> field_simp <;> ring

theorem esuCut_coupling (n : ℕ) : coupling (esuCut ha n) = 2 * Real.pi := by
  have h := coupling_mul_η (esuCut ha n)
  rw [esuCut_η] at h
  simpa [esuCut] using h

include ha in
/-- **THEOREM** (every frame sees `1/a²`). In every rest frame `(G − 2πT)(u, u) = 1/a²`, and the
cuts' cosmological value is `λ + 2πX = 3/a² − 2/a² = 1/a²`. -/
theorem esu_frame_value {u : Fin 4 → ℝ} (hu : IsRestFrame u) :
    u ⬝ᵥ (((staticSphere (kk a)).einstein - (2 * Real.pi) • (esuDensity a • dust 4)) *ᵥ u) =
      kk a := by
  have e : (staticSphere (kk a)).einstein - (2 * Real.pi) • (esuDensity a • dust 4) =
      (-kk a) • minkowskiMatrix 4 := by
    rw [← esu_matrix ha]; rw [neg_smul]; abel
  rw [e, Matrix.smul_mulVec, dotProduct_smul, restFrame_norm hu, smul_eq_mul]; ring

theorem esuCut_lam (n : ℕ) :
    (esuCut ha n).referenceCurvature + 2 * Real.pi * (esuCut ha n).X = kk a := by
  simp only [esuCut, kk, esuDensity]
  have := Real.pi_pos.ne'; have := ha.ne'
  field_simp; ring

/-- **THEOREM** (`locks` for the Einstein static universe). From `locks_iff`: the cuts' cosmological
values are `1/a²`, the value every rest frame sees. -/
theorem esu_locks : ∀ u, IsRestFrame u →
    Tendsto (fun n => defect (esuCut ha n) u / coef (esuCut ha n)) atTop (𝓝 0) := by
  intro u hu
  have h1 : (8 * Real.pi * Unification.Jacobson.newtonG 1 1) = 2 * Real.pi := by
    simp [Unification.Jacobson.newtonG]; ring
  refine (locks_iff (by norm_num) (esuCut ha) (staticSphere (kk a)).einstein
    (esuDensity a • dust 4) 1 1 (fun _ => rfl) (fun _ => rfl)
    (fun _ => rfl) (esuCut_η ha) (esuCut_energy ha) hu (esu_counted ha u hu)).2 ?_
  rw [h1, esu_frame_value ha hu]
  simp only [esuCut_lam ha]
  exact tendsto_const_nhds

/-- **THEOREM-by-construction** (`geometricWhole`: a folded whole whose links are read off a
geometry). The Einstein static universe of radius `a`, `8πG_N = 2π`, dust `ρ₀ = 1/(πa²)`: every cut's
link count in every frame inside its window is the fixed-volume sphere of that frame's own slice,
rounded to whole links; the reference counts the round slice. -/
def geometricWhole :
    FoldedWhole 4 (fun _ => Bool) (fun n => Fin (numLinks (a := a) n)) (fun _ => Fin 2)
      (fun _ => Fin 2) where
  cut := esuCut ha
  G := (staticSphere (kk a)).einstein
  T := esuDensity a • dust 4
  ħ := 1
  η := 1
  G_eq := fun _ => rfl
  T_eq := fun _ => rfl
  ħ_eq := fun _ => rfl
  η_eq := esuCut_η ha
  counted := esu_counted ha
  locks := esu_locks ha
  energy := esuCut_energy ha

/-- **THEOREM** (the limit recovers the Einstein static universe). Through `FoldedWhole.einstein`:
Einstein's equation `G + Λ g = 8πG T` holds with the cuts' cosmological values converging to `Λ`,
and `Λ = 1/a²`. -/
theorem geometricWhole_einstein :
    ∃ Λ : ℝ, Tendsto (geometricWhole ha).lam atTop (𝓝 Λ) ∧
      (geometricWhole ha).G + Λ • minkowskiMatrix 4 =
        (geometricWhole ha).α • (geometricWhole ha).T ∧ Λ = 1 / a ^ 2 := by
  obtain ⟨Λ, hΛ, hE⟩ := (geometricWhole ha).einstein (by norm_num)
  refine ⟨Λ, hΛ, hE, ?_⟩
  have hc : (geometricWhole ha).lam = fun _ => kk a := by
    funext n
    rw [FoldedWhole.lam, ← FoldedWhole.coupling_cut, show (geometricWhole ha).cut n = esuCut ha n
      from rfl, esuCut_coupling]
    exact esuCut_lam ha n
  rw [hc] at hΛ
  exact tendsto_nhds_unique hΛ tendsto_const_nhds

/-- **THEOREM** (the geometry is the library's Einstein static universe). The whole's `G` is
`frameEin` of the Einstein static universe of radius `a` at any point `p`, and its `T` the library's
dust at rest `esuT a ρ₀` there. -/
theorem geometricWhole_is_esu (p : Vec (3 + 1)) :
    (geometricWhole ha).G = frameEin 0 (esuV (n := 3) a) p ∧
      (geometricWhole ha).T = frameT 0 (esuV (n := 3) a) (esuT a (esuDensity a)) p := by
  refine ⟨esu_point_einstein ha.ne' p, ?_⟩
  rw [esu_frameT]
  ext b c
  show (esuDensity a • dust 4) b c = _
  fin_cases b <;> fin_cases c <;> simp [dust, δ]

/-- **THEOREM**. The whole's stress is not a multiple of the metric, so (§4 of `FoldedWhole`) none of
its cuts satisfies `LinkDeficit τ` for any `τ`, nor `Equilibrium` with `ExactLinkDeficit`. -/
theorem geometricWhole_not_vacuum : ¬ ∃ c : ℝ, (geometricWhole ha).T = c • minkowskiMatrix 4 := by
  rintro ⟨c, hc⟩
  have h0 := congrFun (congrFun hc 0) 0
  have h1 := congrFun (congrFun hc 1) 1
  simp [geometricWhole, dust, minkowskiMatrix] at h0 h1
  have : 0 < (a ^ 2)⁻¹ * Real.pi⁻¹ := by have := Real.pi_pos; positivity
  linarith

theorem geometricWhole_no_cut_counted (n : ℕ) (τ : ℝ) : ¬ (esuCut ha n).LinkDeficit τ :=
  (geometricWhole ha).no_cut_counted (by norm_num) (geometricWhole_not_vacuum ha) n τ

/-! ### The matter moves realised as states, frame by frame -/

theorem esuCut_coef_tendsto : Tendsto (fun n => coef (esuCut ha n)) atTop (𝓝 0) := by
  simp_rw [esuCut_coef]
  simpa using ((ell_tendsto (a := a)).pow 4).const_mul (4 * Real.pi) |>.div_const 15

theorem charge_eq (n : ℕ) (u : Fin 4 → ℝ) :
    charge (a := a) n u = coef (esuCut ha n) * (u ⬝ᵥ ((esuDensity a • dust 4) *ᵥ u) + -esuDensity a) :=
  rfl

/-- **THEOREM** (each frame's whole move is a state, for all large `n`). In every frame `u` the
charge cut `n` is asked for, `coef_n (T(u,u) + X)`, tends to `0`; once it is at most `qm` the move
`ε = 1` of the two-level matter is the state `ρ + δ u` itself, not only a first-order direction. -/
theorem esu_realised (u : Fin 4 → ℝ) : ∀ᶠ n in atTop, |charge (a := a) n u| ≤ qm ∧
    ((esuCut ha n).fam u 1).mat = (esuCut ha n).ρ.mat + (esuCut ha n).δ u := by
  have hq : Tendsto (fun n => charge (a := a) n u) atTop (𝓝 0) := by
    simp_rw [charge_eq ha]
    simpa using (esuCut_coef_tendsto ha).mul_const
      (u ⬝ᵥ ((esuDensity a • dust 4) *ᵥ u) + -esuDensity a)
  have hev : ∀ᶠ n in atTop, |charge (a := a) n u| ≤ qm := by
    have := (continuous_abs.tendsto 0).comp hq
    rw [abs_zero] at this
    exact this.eventually (ge_mem_nhds qm_pos)
  filter_upwards [hev] with n hn
  exact ⟨hn, famM_one hn⟩

theorem esuCut_remainder (n : ℕ) (u : Fin 4 → ℝ) :
    remainder (esuCut ha n) u = twoRemainder (charge (a := a) n u) := by
  simp only [remainder, finiteMatter, twoRemainder, ExchangeBall.deltaK, esuCut, deltaK_δm]
  ring

/-- **THEOREM** (the remainder of the whole move is second order). In every rest frame the
remainder `D_n(u)` (the first law's prediction less the entropy the matter gains on the whole move)
is eventually `≥ 0` and `D_n(u)/coef_n → 0`. (The proof bounds it by
`coef_n² (T(u,u) + X)² (1/p₀ + 1/p₁)` through `twoRemainder_bounds`.) -/
theorem esu_remainder (u : Fin 4 → ℝ) :
    (∀ᶠ n in atTop, 0 ≤ remainder (esuCut ha n) u) ∧
      Tendsto (fun n => remainder (esuCut ha n) u / coef (esuCut ha n)) atTop (𝓝 0) := by
  set c := u ⬝ᵥ ((esuDensity a • dust 4) *ᵥ u) + -esuDensity a
  set C := 1 / pr 0 + 1 / pr 1
  have hb : ∀ᶠ n in atTop, 0 ≤ remainder (esuCut ha n) u ∧
      remainder (esuCut ha n) u / coef (esuCut ha n) ≤ coef (esuCut ha n) * (c ^ 2 * C) := by
    filter_upwards [esu_realised ha u] with n hn'
    have hn := hn'.1
    obtain ⟨-, h0, h1⟩ := twoRemainder_bounds hn
    rw [esuCut_remainder] at *
    have hcoef : 0 < coef (esuCut ha n) := areaDeficitCoefficient_pos (by norm_num) (ell_pos ha n)
    refine ⟨h0, ?_⟩
    rw [div_le_iff₀ hcoef]
    rw [charge_eq ha] at h1
    calc twoRemainder (charge (a := a) n u) ≤ (coef (esuCut ha n) * c) ^ 2 * C := by
          rw [charge_eq ha]; exact h1
      _ = coef (esuCut ha n) * (c ^ 2 * C) * coef (esuCut ha n) := by ring
  refine ⟨hb.mono fun _ h => h.1, ?_⟩
  have hlim : Tendsto (fun n => coef (esuCut ha n) * (c ^ 2 * C)) atTop (𝓝 0) := by
    simpa using (esuCut_coef_tendsto ha).mul_const (c ^ 2 * C)
  refine squeeze_zero' ?_ (hb.mono fun n h => h.2) hlim
  filter_upwards [hb] with n hn
  exact div_nonneg hn.1 (areaDeficitCoefficient_pos (by norm_num) (ell_pos ha n)).le

/-- **THEOREM** (`locks` for the whole moves). In every rest frame the defect of the whole move,
`δS_area + (S(fam u 1) − S(ρ))`, per coefficient tends to `0`: `locks` holds with realised states
in place of first-order directions. -/
theorem esu_locks_finite : ∀ u, IsRestFrame u →
    Tendsto (fun n => ((esuCut ha n).deltaS_area u + finiteMatter (esuCut ha n) u) /
      coef (esuCut ha n)) atTop (𝓝 0) := by
  intro u hu
  simp_rw [finite_defect_eq, sub_div]
  simpa using (esu_locks ha u hu).sub (esu_remainder ha u).2

end ESU

/-! ## §4. No cut realises every frame's move -/

/-- **THEOREM** (no cut of a folded whole with matter realises every frame as a state). If `T` is
not a multiple of `g`, then for every cut `n` some rest frame's charge `coef_n (T(u,u) + X_n)` is
reached by no state of the cut's (finite) matter sector. From `CutStationarity.
finite_charge_forces_vacuum`. So in `geometricWhole` the realised moves of `esu_realised` are
frame by frame, never for all frames of one cut (`geometricWhole_no_cut_realises`). -/
theorem no_cut_realises {V L S ι : ℕ → Type*} [∀ n, DecidableEq (V n)]
    [∀ n, Fintype (L n)] [∀ n, DecidableEq (L n)] [∀ n, Fintype (S n)] [∀ n, DecidableEq (S n)]
    [∀ n, Fintype (ι n)] [∀ n, DecidableEq (ι n)] {d : ℕ} (hd : 2 ≤ d)
    (W : FoldedWhole d V L S ι) (hT : ¬ ∃ c : ℝ, W.T = c • minkowskiMatrix d) (n : ℕ) :
    ¬ ∀ u, IsRestFrame u → ∃ σ : DensityMatrix (ι n),
      (σ.mat * (W.cut n).modular.boost).trace.re -
          ((W.cut n).ρ.mat * (W.cut n).modular.boost).trace.re =
        coef (W.cut n) * (u ⬝ᵥ ((W.cut n).stress *ᵥ u) + (W.cut n).X) := by
  intro h
  classical
  let σ : (Fin d → ℝ) → DensityMatrix (ι n) := fun u =>
    if hu : IsRestFrame u then Classical.choose (h u hu) else (W.cut n).ρ
  have hc : 0 < coef (W.cut n) := areaDeficitCoefficient_pos hd (W.cut n).ℓ_pos
  refine hT ?_
  rw [← W.T_eq n]
  refine Unification.RegistrationCore.CutStationarity.finite_charge_forces_vacuum hd _
    (W.cut n).stress_symm (W.cut n).X _ hc (W.cut n).ρ (W.cut n).modular.boost σ fun u hu => ?_
  simp only [σ, hu, ↓reduceDIte]
  exact Classical.choose_spec (h u hu)

/-- **THEOREM**. No cut of `geometricWhole` realises every frame's move as a state. -/
theorem geometricWhole_no_cut_realises {a : ℝ} (ha : 0 < a) (n : ℕ) :
    ¬ ∀ u, IsRestFrame u → ∃ σ : DensityMatrix (Fin 2),
      (σ.mat * (esuCut ha n).modular.boost).trace.re -
          ((esuCut ha n).ρ.mat * (esuCut ha n).modular.boost).trace.re =
        coef (esuCut ha n) * (u ⬝ᵥ ((esuCut ha n).stress *ᵥ u) + (esuCut ha n).X) :=
  no_cut_realises (by norm_num) (geometricWhole ha) (geometricWhole_not_vacuum ha) n

end

end Unification.RegistrationCore.GeometricWhole

#print axioms Unification.RegistrationCore.GeometricWhole.tol_div_coef
#print axioms Unification.RegistrationCore.GeometricWhole.counted_of_slices
#print axioms Unification.RegistrationCore.GeometricWhole.locks_iff
#print axioms Unification.RegistrationCore.GeometricWhole.finite_defect_eq
#print axioms Unification.RegistrationCore.GeometricWhole.log_pr
#print axioms Unification.RegistrationCore.GeometricWhole.kl_term
#print axioms Unification.RegistrationCore.GeometricWhole.famM_one
#print axioms Unification.RegistrationCore.GeometricWhole.twoRemainder_bounds
#print axioms Unification.RegistrationCore.GeometricWhole.exists_bias
#print axioms Unification.RegistrationCore.GeometricWhole.fixedRadius_spec
#print axioms Unification.RegistrationCore.GeometricWhole.refRadius_spec
#print axioms Unification.RegistrationCore.GeometricWhole.linkCount_spec
#print axioms Unification.RegistrationCore.GeometricWhole.polyArea_bounds
#print axioms Unification.RegistrationCore.GeometricWhole.geoBias_spec
#print axioms Unification.RegistrationCore.GeometricWhole.kk_window
#print axioms Unification.RegistrationCore.GeometricWhole.esuCut
#print axioms Unification.RegistrationCore.GeometricWhole.esuCut_energy
#print axioms Unification.RegistrationCore.GeometricWhole.esuCut_reference
#print axioms Unification.RegistrationCore.GeometricWhole.esuCut_slice
#print axioms Unification.RegistrationCore.GeometricWhole.esu_counted
#print axioms Unification.RegistrationCore.GeometricWhole.esu_matrix
#print axioms Unification.RegistrationCore.GeometricWhole.esu_frame_value
#print axioms Unification.RegistrationCore.GeometricWhole.esuCut_lam
#print axioms Unification.RegistrationCore.GeometricWhole.esu_locks
#print axioms Unification.RegistrationCore.GeometricWhole.geometricWhole
#print axioms Unification.RegistrationCore.GeometricWhole.geometricWhole_einstein
#print axioms Unification.RegistrationCore.GeometricWhole.geometricWhole_is_esu
#print axioms Unification.RegistrationCore.GeometricWhole.geometricWhole_not_vacuum
#print axioms Unification.RegistrationCore.GeometricWhole.geometricWhole_no_cut_counted
#print axioms Unification.RegistrationCore.GeometricWhole.esu_realised
#print axioms Unification.RegistrationCore.GeometricWhole.esuCut_remainder
#print axioms Unification.RegistrationCore.GeometricWhole.esu_remainder
#print axioms Unification.RegistrationCore.GeometricWhole.esu_locks_finite
#print axioms Unification.RegistrationCore.GeometricWhole.no_cut_realises
#print axioms Unification.RegistrationCore.GeometricWhole.geometricWhole_no_cut_realises
