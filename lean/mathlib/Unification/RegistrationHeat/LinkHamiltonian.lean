import Unification.RegistrationHeat.BallDeficit
import Unification.RegistrationHeat.LinkCurvature

/-!
# The time–time equation from link counts, with matter (section AK)

Section AK of `docs/REGISTRATION_HEAT.md`. Section AE derived Einstein's time–time equation in the
static frame from link counting (`ExchangeBall.time_time_within_links`), with `G₀₀ = 3K` carried as
a COMPARISON hypothesis. Section AF computed the Einstein tensor of
`confStatic U V = −e^{2U} (dx⁰)² + e^{2V} |dx|²` (`einC_00`: the time–time component is
`N² (½ R[h] − Λ)`) and built the Einstein static universe (`esu_einstein`). Here the two are joined.

**§1 The static observer's frame.** `frame`: components in the orthonormal frame of a record at
rest, `e₀ = ∂₀/N`, `eᵢ = e^{−V} ∂ᵢ`. `frame_metric` (THEOREM): in it the metric is `η`.
`frameEin_00` (THEOREM): the frame's `G(e₀, e₀)` is `½ R[h]`, for every lapse, at every point.
`frameT_00`: the frame's `T(e₀, e₀)` is AF's `ρ`.

**§2 `hG00` discharged.** `scalarH_of_jet` (THEOREM): a slice with the 2-jet of constant curvature
`K` at `p` (`SliceJet`) has `R[h] = n(n − 1) K` there; `jetV`, `jetV_jet`: a smooth witness for
every `K`. `esu_scalarH` (AF): the Einstein static universe has `R[h] = 6/a²` at every point.
`G00_of_slice` (THEOREM): `R[h] = 6K ⇒ G(e₀, e₀) = 3K`. `time_time_static` (THEOREM):
`time_time_within_links` with `hG00` replaced by `B.einstein = frameEin U V p` and `R[h] = 6K`.

**§3 The link route without the Einstein tensor.** `deltaA_balance`, `sphere_frame_bound`
(THEOREM): in any rest frame `u` in which the links count spheres of the slice `K`, with
`BallModularEnergy` and stationarity in that frame,
`|3K − 3K' − α (T(u, u) + X)| ≤ tol/(4πℓ⁴/15)`, `α = 8πG`, `G = a/(4ħE)`.

**§4 The Hamiltonian constraint as a link statement.** `hamiltonian_from_links` (THEOREM): on
`ConformalLinks`, at a point whose link-counted slice has `R[h] = 6K`, the static frame's link
statement, `BallModularEnergy`, stationarity and `ModularIsBoost` (a field of `ExchangeBall`) give
`|R[h] − 2αρ − 2(3K' + αX)| ≤ 2 tol/(4πℓ⁴/15)`, `R[h]` the scalar curvature of the link-counted
metric and `ρ` the energy density the record at rest reads. `links_meet_einstein` (THEOREM): where
AF's Einstein equation also holds with `Λ`, `|Λ − (3K' + αX)| ≤ tol/(4πℓ⁴/15)`.

**§5 The Einstein static universe.** `esu_time_time` (THEOREM): `|3/a² − 3K' − α(ρ₀ + X)| ≤ …`
at every point. `esu_link_lambda` (THEOREM): with AF's dust `αρ₀ = 2/a²`, the link route says
`|1/a² − (3K' + αX)| ≤ …`: it fixes the combination `3K' + αX` to be AF's `Λ = 1/a²` and leaves
`K'` and `X` separately free. `esu_links_and_counts` (THEOREM): with the count ratio's equation
(`LapseEqH`, uniform `N`) the link route fixes `αρ₀` and `Λ` separately, to within the tolerance.

**§6 Other frames.** `two_frames` (THEOREM): sphere counts of one slice `K` in two rest frames force
`|α (T(u, u) − T(v, v))| ≤ 2 tol/(4πℓ⁴/15)`. `esu_every_frame` (THEOREM): in the Einstein static
universe `G(u, u) = 3/a² + (2/a²) Σᵢ uᵢ²` and `T(u, u) = ρ₀ (u⁰)²` for every rest frame, and every
frame's equation holds exactly when `λ + αX = 1/a²`. `esu_boosted_counts` (THEOREM): constant-curvature sphere counts in a boosted frame `u`
force `(2/a²) Σᵢ uᵢ² ≤ 2 tol/(4πℓ⁴/15)`: a boosted frame's ball is not a constant-curvature ball.
-/

namespace Unification.RegistrationCore.LinkHamiltonian

open Matrix
open Unification.Geometry
open Unification.Geometry.StaticConformal
open Unification.Geometry.StaticWitness
open Unification.Geometry.ConformallyFlat (eφ ev_eφ)
open Unification.Geometry.ConformalFRW (δ δ_self δ_ne ev_C η_apply eta_of_zero eta_of_ne)
open Unification.Geometry.ConformalCongruence (coord ev_coord D_coord spw spw_zero sqDist ev_sqDist
  D_sqDist)
open Unification.Jacobson (minkowskiMatrix minkowskiForm basisVec)
open Unification.EntanglementEquilibrium
open Unification.RegistrationCore.CutEquilibrium
open Unification.Geometry.SmallBall

noncomputable section

/-! ## §1 The static observer's orthonormal frame -/

section Frame

variable {n : ℕ} {U V : Scalar (n + 1)}

/-- The length of the coordinate vector `∂_a` at `p`: `N = e^U` for `a = 0`, `e^V` for a spatial
direction. -/
def scale (U V : Scalar (n + 1)) (p : Vec (n + 1)) (a : Fin (n + 1)) : ℝ :=
  Real.exp (ev p ((Fin.cons U fun _ => V : Fin (n + 1) → Scalar (n + 1)) a))

theorem scale_pos (U V : Scalar (n + 1)) (p : Vec (n + 1)) (a : Fin (n + 1)) :
    0 < scale U V p a := Real.exp_pos _

/-- Components in the orthonormal frame of a record at rest at `p`: `e₀ = ∂₀/N`, `eᵢ = e^{−V} ∂ᵢ`. -/
def frame (U V : Scalar (n + 1)) (p : Vec (n + 1)) (M : Fin (n + 1) → Fin (n + 1) → ℝ) :
    Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
  fun a b => M a b / (scale U V p a * scale U V p b)

theorem exp_two (t : ℝ) : Real.exp (2 * t) = Real.exp t * Real.exp t := by
  rw [← Real.exp_add]; ring_nf

/-- **THEOREM** (the frame is orthonormal). The metric `confStatic U V` at `p` in the frame is `η`. -/
theorem frame_metric (p : Vec (n + 1)) :
    frame U V p (fun a b => ev p ((confStatic U V).g a b)) = minkowskiMatrix (n + 1) := by
  ext a b
  simp only [frame, ev_g, scale, η_apply]
  by_cases h : a = b
  · subst h
    rw [exp_two]
    have := Real.exp_pos (ev p ((Fin.cons U fun _ => V : Fin (n + 1) → Scalar (n + 1)) a))
    field_simp
  · simp [δ_ne h]

/-- The Einstein tensor of `confStatic U V` at `p` in the static observer's frame. -/
def frameEin (U V : Scalar (n + 1)) (p : Vec (n + 1)) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
  frame U V p (einC U V 0 p)

/-- A tensor field's components at `p` in the static observer's frame. -/
def frameT (U V : Scalar (n + 1)) (T : Tensor (n + 1)) (p : Vec (n + 1)) :
    Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
  frame U V p (fun a b => ev p (T a b))

theorem scale_zero (p : Vec (n + 1)) :
    scale U V p 0 * scale U V p 0 = ev p (StaticEinstein.lapse U) ^ 2 := by
  rw [lapse_sq, exp_two]; rfl

/-- **THEOREM** (`G(e₀, e₀) = ½ R[h]`). For every lapse `N = e^U`, at every point, the Einstein tensor
of `confStatic U V` in the static observer's frame has time–time component `½ R[h]`. -/
theorem frameEin_00 (hU : D 0 U = 0) (hV : D 0 V = 0) (p : Vec (n + 1)) :
    frameEin U V p 0 0 = 1 / 2 * scalarH V p := by
  have hN := (StaticEinstein.lapse_pos U p).ne'
  rw [frameEin, frame, scale_zero, einC_00 hU hV]
  field_simp
  ring

/-- **THEOREM**. The time–time component of `T` in the static observer's frame is AF's `ρ`. -/
theorem frameT_00 (T : Tensor (n + 1)) (p : Vec (n + 1)) : frameT U V T p 0 0 = rho U T p := by
  rw [frameT, frame, scale_zero, rho]

theorem quad_e0 {d : ℕ} [NeZero d] (M : Matrix (Fin d) (Fin d) ℝ) :
    basisVec (0 : Fin d) ⬝ᵥ (M *ᵥ basisVec 0) = M 0 0 := by
  simp [basisVec, Matrix.mulVec_single]

end Frame

/-! ## §2 `G₀₀ = 3K` from AF's Einstein tensor -/

section Slice

variable {n : ℕ} {U V : Scalar (n + 1)}

/-- The 2-jet at `p` of a slice of constant curvature `K` in conformally flat form
`e^{2V} δ`, `e^V = (1 + K|x|²/4)^{−1}`: `V = 0`, `∇V = 0`, `∂ᵢ∂ⱼV = −(K/2) δᵢⱼ` (spatial), no
time derivatives. -/
def SliceJet (V : Scalar (n + 1)) (p : Vec (n + 1)) (K : ℝ) : Prop :=
  ev p V = 0 ∧ (∀ a, j1 V p a = 0) ∧ ∀ a b, j2 V p a b = -(K / 2) * spw a * δ a b

/-- **THEOREM** (the slice's curvature from its jet). `R[h] = n(n − 1) K` at `p`. -/
theorem scalarH_of_jet {p : Vec (n + 1)} {K : ℝ} (hJ : SliceJet V p K) :
    scalarH V p = n * ((n : ℝ) - 1) * K := by
  obtain ⟨h0, h1, h2⟩ := hJ
  have hs : ∑ a, j2 V p a a = -(K / 2) * n := by
    simp only [h2, δ_self, mul_one, ← Finset.mul_sum, sum_spw]
  have hv : ∑ a, j1 V p a * j1 V p a = 0 := by simp [h1]
  rw [scalarH, h0, hs, hv]
  simp
  ring

/-- A smooth conformal exponent with the constant-curvature jet at the origin, for every `K`:
`V = −(K/4)|x|²`. -/
def jetV (K : ℝ) : Scalar (n + 1) := C (-(K / 4)) * sqDist 0

theorem D0_jetV (K : ℝ) : D 0 (jetV (n := n) K) = 0 := by
  simp only [jetV, D_mul, D_const, D_sqDist, spw_zero, zero_mul, mul_zero, zero_add,
    FrameGramSchmidt.C_zero]

/-- **THEOREM** (the jet is inhabited for every `K`). -/
theorem jetV_jet (K : ℝ) : SliceJet (jetV (n := n) K) 0 K := by
  refine ⟨by simp [jetV, ev_sqDist], fun a => ?_, fun a b => ?_⟩
  · simp [j1, jetV, D_mul, D_const, D_sqDist, ev_coord]
  · simp only [j2, jetV, D_mul, D_const, D_sqDist, D_coord, map_sub, zero_mul, zero_add,
      sub_zero, map_mul, ev_C]
    by_cases h : a = b
    · subst h; simp [δ_self]; ring
    · simp [δ_ne h, δ_ne (Ne.symm h)]

/-- **THEOREM** (`G(e₀, e₀) = 3K`). On a slice with `R[h] = 6K` (`n = 3`), for every lapse, the
Einstein tensor of `confStatic U V` in the static observer's frame has `G(e₀, e₀) = 3K`. -/
theorem G00_of_slice {U V : Scalar (3 + 1)} (hU : D 0 U = 0) (hV : D 0 V = 0) {p : Vec (3 + 1)}
    {K : ℝ} (hR : scalarH V p = 6 * K) : frameEin U V p 0 0 = 3 * K := by
  rw [frameEin_00 hU hV, hR]; ring

/-- `R[h] = 6K` at a constant-curvature jet (`n = 3`). -/
theorem scalarH_six {V : Scalar (3 + 1)} {p : Vec (3 + 1)} {K : ℝ} (hJ : SliceJet V p K) :
    scalarH V p = 6 * K := by
  rw [scalarH_of_jet hJ]; norm_num

/-- `R[h] = 6/a²` everywhere in the Einstein static universe (`n = 3`). -/
theorem esu_scalarH_six {a : ℝ} (ha : a ≠ 0) (p : Vec (3 + 1)) :
    scalarH (esuV (n := 3) a) p = 6 * (1 / a ^ 2) := by
  rw [esu_scalarH ha]; norm_num; ring

end Slice

/-! ## §2′ `time_time_within_links` with `hG00` a theorem -/

section TimeTime

variable {Vx L S ι : Type*} [DecidableEq Vx] [Fintype L] [DecidableEq L] [Fintype S]
  [DecidableEq S] [Fintype ι] [DecidableEq ι]

/-- `α = 8πG`, `G = a/(4ħE)`, of an exchange ball. -/
abbrev α (B : ExchangeBall 4 Vx L S ι) : ℝ := 8 * Real.pi * Unification.Jacobson.newtonG B.ħ B.η

/-- **THEOREM** (Einstein's time–time equation from link counts, `hG00` discharged). If the
exchange ball's Einstein matrix is the Einstein tensor of `confStatic U V` at `p` in the static
observer's frame, and the link-counted slice has `R[h] = 6K` at `p` (`scalarH_six` at a
constant-curvature jet, `esu_scalarH_six` in the Einstein static universe), then with `λ = 3K'`,
the link statement in the static frame and for the reference, and `BallModularEnergy` and
stationarity in that frame:
`|3K − 3K' − 8πG (T₀₀ + X)| ≤ tol/(4πℓ⁴/15)`. -/
theorem time_time_static (B : ExchangeBall 4 Vx L S ι) {U V : Scalar (3 + 1)} (hU : D 0 U = 0)
    (hV : D 0 V = 0) {p : Vec (3 + 1)} {K K' τ : ℝ} (hR : scalarH V p = 6 * K)
    (hG : B.einstein = frameEin U V p)
    (hlam : B.referenceCurvature = 3 * K') (hK : 16 * |K| * B.ℓ ^ 2 ≤ 1)
    (hK' : 16 * |K'| * B.ℓ ^ 2 ≤ 1) (hu : B.SphereCountedIn K τ (basisVec (0 : Fin 4)))
    (h0 : B.ReferenceCounted K' τ)
    (hM : B.deltaK (basisVec 0) = areaDeficitCoefficient 4 B.ℓ *
      (basisVec (0 : Fin 4) ⬝ᵥ (B.stress *ᵥ basisVec 0) + B.X))
    (hEq : B.deltaS_area (basisVec 0) + B.deltaS_matter (basisVec 0) = 0) :
    |3 * K - 3 * K' - α B * (basisVec (0 : Fin 4) ⬝ᵥ (B.stress *ᵥ basisVec 0) + B.X)| ≤
      ExchangeBall.tol K K' τ B.ℓ / (4 * Real.pi * B.ℓ ^ 4 / 15) := by
  have hG00 : basisVec (0 : Fin 4) ⬝ᵥ (B.einstein *ᵥ basisVec (0 : Fin 4)) = 3 * K := by
    rw [quad_e0, hG]; exact G00_of_slice hU hV hR
  exact B.time_time_within_links hG00 hlam hK hK' hu h0 hM hEq

/-! ## §3 The link route in one frame, without the Einstein tensor -/

/-- **THEOREM** (the balance in one frame). With `BallModularEnergy` and stationarity in frame `u`,
the link-count area change is `δA = −α · coef · (T(u, u) + X)`. -/
theorem deltaA_balance (B : ExchangeBall 4 Vx L S ι) {u : Fin 4 → ℝ}
    (hM : B.deltaK u = areaDeficitCoefficient 4 B.ℓ * (u ⬝ᵥ (B.stress *ᵥ u) + B.X))
    (hEq : B.deltaS_area u + B.deltaS_matter u = 0) :
    B.deltaA u = -(α B * areaDeficitCoefficient 4 B.ℓ * (u ⬝ᵥ (B.stress *ᵥ u) + B.X)) := by
  set coef := areaDeficitCoefficient 4 B.ℓ
  have hαη : α B * B.η = 2 * Real.pi / B.ħ := by
    rw [α, Unification.Jacobson.newtonG]
    field_simp [B.η_pos.ne', B.ħ_pos.ne']
    ring
  have hs := hEq
  rw [B.deltaS_area_eq, B.deltaS_matter_eq, hM] at hs
  have hη := B.η_pos
  have : B.η * (B.deltaA u + α B * coef * (u ⬝ᵥ (B.stress *ᵥ u) + B.X)) = 0 := by
    have e : B.η * (α B * coef * (u ⬝ᵥ (B.stress *ᵥ u) + B.X)) =
        2 * Real.pi / B.ħ * (coef * (u ⬝ᵥ (B.stress *ᵥ u) + B.X)) := by
      rw [← hαη]; ring
    rw [mul_add, e]; linarith
  have := (mul_eq_zero.mp this).resolve_left hη.ne'
  linarith

/-- **THEOREM** (the link route in frame `u`). If in rest frame `u` the links count spheres of the
slice of curvature `K` (and the reference those of `K'`), with `BallModularEnergy` and stationarity
in that frame, then `|3K − 3K' − α (T(u, u) + X)| ≤ tol/(4πℓ⁴/15)`. No Einstein tensor enters. -/
theorem sphere_frame_bound (B : ExchangeBall 4 Vx L S ι) {K K' τ : ℝ}
    (hK : 16 * |K| * B.ℓ ^ 2 ≤ 1) (hK' : 16 * |K'| * B.ℓ ^ 2 ≤ 1) {u : Fin 4 → ℝ}
    (hu : B.SphereCountedIn K τ u) (h0 : B.ReferenceCounted K' τ)
    (hM : B.deltaK u = areaDeficitCoefficient 4 B.ℓ * (u ⬝ᵥ (B.stress *ᵥ u) + B.X))
    (hEq : B.deltaS_area u + B.deltaS_matter u = 0) :
    |3 * K - 3 * K' - α B * (u ⬝ᵥ (B.stress *ᵥ u) + B.X)| ≤
      ExchangeBall.tol K K' τ B.ℓ / (4 * Real.pi * B.ℓ ^ 4 / 15) := by
  have hD := B.deficit_in_frame hK hK' hu h0
  rw [deltaA_balance B hM hEq, areaDeficitCoefficient_four] at hD
  have hc : 0 < 4 * Real.pi * B.ℓ ^ 4 / 15 := by have := B.ℓ_pos; positivity
  rw [le_div_iff₀ hc]
  have e : -(α B * (4 * Real.pi * B.ℓ ^ 4 / 15) * (u ⬝ᵥ (B.stress *ᵥ u) + B.X)) +
      4 * Real.pi * B.ℓ ^ 4 / 15 * (3 * K - 3 * K') =
      (3 * K - 3 * K' - α B * (u ⬝ᵥ (B.stress *ᵥ u) + B.X)) * (4 * Real.pi * B.ℓ ^ 4 / 15) := by
    ring
  rw [e, abs_mul, abs_of_pos hc] at hD
  exact hD

/-! ## §4 The Hamiltonian constraint as a link statement -/

/-- **THEOREM** (energy density from the link counts of small spheres). On `ConformalLinks`
(`h = e^{2V} δ` read off isotropic link counts, `N = e^U` a count ratio), at a point `p` whose
link-counted slice has `R[h] = 6K`: if the exchange ball's matter is the energy–momentum `T` in the
static observer's frame (`hT`), the links crossing the static frame's ball count spheres of the
slice `K` and the reference's those of `K'` (to within `τ`), and `BallModularEnergy` and
stationarity hold in the static frame (with `ModularIsBoost`, a field of `ExchangeBall`), then
`V = ½ log N_μ(e₀)` and
`|R[h] − 2αρ − 2(3K' + αX)| ≤ 2 tol/(4πℓ⁴/15)`,
with `R[h]` the library's scalar curvature of the link-counted metric and `ρ = T₀₀/N²`: the
Hamiltonian constraint with `Λ = 3K' + αX`, to within the link granularity. -/
theorem hamiltonian_from_links (B : ExchangeBall 4 Vx L S ι) {P : Type*} [Preorder P]
    {U V : Scalar (3 + 1)} (Lk : LinkCurvature.ConformalLinks P U V) (hV : D 0 V = 0)
    {T : Tensor (3 + 1)} {p : Vec (3 + 1)} {K K' τ : ℝ} (hR : scalarH V p = 6 * K)
    (hT : B.stress = frameT U V T p) (hK : 16 * |K| * B.ℓ ^ 2 ≤ 1)
    (hK' : 16 * |K'| * B.ℓ ^ 2 ≤ 1) (hu : B.SphereCountedIn K τ (basisVec (0 : Fin 4)))
    (h0 : B.ReferenceCounted K' τ)
    (hM : B.deltaK (basisVec 0) = areaDeficitCoefficient 4 B.ℓ *
      (basisVec (0 : Fin 4) ⬝ᵥ (B.stress *ᵥ basisVec 0) + B.X))
    (hEq : B.deltaS_area (basisVec 0) + B.deltaS_matter (basisVec 0) = 0) :
    ev p V = Real.log (LinkCrofton.linkCount (Lk.μ p) LinkCrofton.e₀) / 2 ∧
      |ev p (scalarCurvature (confStatic 0 V)) - 2 * α B * rho U T p - 2 * (3 * K' + α B * B.X)| ≤
        2 * (ExchangeBall.tol K K' τ B.ℓ / (4 * Real.pi * B.ℓ ^ 4 / 15)) := by
  refine ⟨Lk.V_of_links p, ?_⟩
  have hb := sphere_frame_bound B hK hK' hu h0 hM hEq
  rw [quad_e0, hT, frameT_00] at hb
  rw [← scalarH_eq hV, hR]
  have e : 6 * K - 2 * α B * rho U T p - 2 * (3 * K' + α B * B.X) =
      2 * (3 * K - 3 * K' - α B * (rho U T p + B.X)) := by ring
  rw [e, abs_mul, abs_two]
  linarith

/-- **THEOREM** (the link route meets AF's Einstein equation). If, besides the hypotheses of
`hamiltonian_from_links` (without `ConformalLinks`), AF's Einstein equation holds at `p` with
cosmological term `Λ` and coupling `α = 8πG`, then `|Λ − (3K' + αX)| ≤ tol/(4πℓ⁴/15)`: the link
route fixes the combination `3K' + αX`, and it is Einstein's `Λ`. -/
theorem links_meet_einstein (B : ExchangeBall 4 Vx L S ι) {U V : Scalar (3 + 1)} (hU : D 0 U = 0)
    (hV : D 0 V = 0) {T : Tensor (3 + 1)} {p : Vec (3 + 1)} {K K' τ Λ : ℝ}
    (hR : scalarH V p = 6 * K) (hE : Einstein U V T Λ (α B) p)
    (hT : B.stress = frameT U V T p) (hK : 16 * |K| * B.ℓ ^ 2 ≤ 1)
    (hK' : 16 * |K'| * B.ℓ ^ 2 ≤ 1) (hu : B.SphereCountedIn K τ (basisVec (0 : Fin 4)))
    (h0 : B.ReferenceCounted K' τ)
    (hM : B.deltaK (basisVec 0) = areaDeficitCoefficient 4 B.ℓ *
      (basisVec (0 : Fin 4) ⬝ᵥ (B.stress *ᵥ basisVec 0) + B.X))
    (hEq : B.deltaS_area (basisVec 0) + B.deltaS_matter (basisVec 0) = 0) :
    |Λ - (3 * K' + α B * B.X)| ≤ ExchangeBall.tol K K' τ B.ℓ / (4 * Real.pi * B.ℓ ^ 4 / 15) := by
  have hb := sphere_frame_bound B hK hK' hu h0 hM hEq
  rw [quad_e0, hT, frameT_00] at hb
  have hH := ((einstein_iff hU hV T Λ (α B) p).1 hE).1
  rw [hR] at hH
  have e : Λ - (3 * K' + α B * B.X) = 3 * K - 3 * K' - α B * (rho U T p + B.X) := by
    linear_combination (-1 / 2 : ℝ) * hH
  rw [e]; exact hb

end TimeTime

/-! ## Frame components of a fluid at rest and of the Einstein tensor where Einstein holds -/

section FrameFluid

variable {n : ℕ} {U V : Scalar (n + 1)}

/-- **THEOREM**. A fluid at rest in the static observer's frame: `T(e₀, e₀) = ρ`,
`T(eᵢ, eⱼ) = P δᵢⱼ`, no mixed components. -/
theorem frameT_fluid (ρ P : Scalar (n + 1)) (p : Vec (n + 1)) (b c : Fin (n + 1)) :
    frameT U V (fluid U V ρ P) p b c =
      ev p ρ * δ b 0 * δ c 0 + ev p P * (1 - δ b 0) * δ b c := by
  have hU := Real.exp_pos (ev p U)
  have hV := Real.exp_pos (ev p V)
  simp only [frameT, frame, scale, fluid, map_add, map_mul, ev_C, ev_eφ]
  rcases Fin.eq_zero_or_eq_succ b with rfl | ⟨i, rfl⟩ <;>
  rcases Fin.eq_zero_or_eq_succ c with rfl | ⟨j, rfl⟩
  · simp only [δ_self, Fin.cons_zero, exp_split]; field_simp; ring
  · simp [δ_ne (Fin.succ_ne_zero j).symm, δ_ne (Fin.succ_ne_zero j)]
  · simp [δ_ne (Fin.succ_ne_zero i)]
  · simp only [δ_ne (Fin.succ_ne_zero _), Fin.cons_succ, exp_split]; field_simp; ring

theorem einC_lam (Λ : ℝ) (p : Vec (n + 1)) (b c : Fin (n + 1)) :
    einC U V Λ p b c = einC U V 0 p b c + Λ * ev p ((confStatic U V).g b c) := by
  simp only [einC]; ring

/-- **THEOREM** (the frame Einstein tensor where Einstein holds). If Einstein's equation holds at
`p`, then in the static observer's frame `G = α T − Λ η`. -/
theorem frameEin_of_einstein {T : Tensor (n + 1)} {Λ α : ℝ} {p : Vec (n + 1)}
    (hE : Einstein U V T Λ α p) :
    frameEin U V p = α • frameT U V T p - Λ • minkowskiMatrix (n + 1) := by
  ext b c
  have h := congrFun (congrFun hE b) c
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, atPoint] at h
  have hm := congrFun (congrFun (frame_metric (U := U) (V := V) p) b) c
  simp only [frame] at hm
  have hs := mul_pos (scale_pos U V p b) (scale_pos U V p c)
  have h' : einC U V 0 p b c = α * ev p (T b c) - Λ * ev p ((confStatic U V).g b c) := by
    have := einC_lam (U := U) (V := V) Λ p b c
    simp only [einC] at this h ⊢
    linarith
  simp only [frameEin, frameT, frame, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, h', ← hm]
  field_simp

end FrameFluid

/-! ## §5 The Einstein static universe: link route against AF's exact solution -/

section ESU

/-- The dust of the Einstein static universe: density `ρ₀` at rest, no stress, `N = 1`. -/
def esuT (a ρ₀ : ℝ) : Tensor (3 + 1) := fluid 0 (esuV (n := 3) a) (C ρ₀) 0

theorem esu_frameT_00 (a ρ₀ : ℝ) (p : Vec (3 + 1)) :
    frameT 0 (esuV (n := 3) a) (esuT a ρ₀) p 0 0 = ρ₀ := by
  rw [frameT_00, esuT, rho_fluid, ev_C]

/-- **THEOREM** (`G(e₀, e₀) = 3/a²` in the Einstein static universe, at every point). -/
theorem esu_G00 {a : ℝ} (ha : a ≠ 0) (p : Vec (3 + 1)) :
    frameEin 0 (esuV (n := 3) a) p 0 0 = 3 * (1 / a ^ 2) :=
  G00_of_slice (map_zero _) (D0_esuV a) (esu_scalarH_six ha p)

/-- **THEOREM** (AF's solution in `n = 3`). With `α ρ₀ = 2/a²`, Einstein's equation holds at every
point with `Λ = 1/a²`. -/
theorem esu_einstein_three {a α ρ₀ : ℝ} (ha : a ≠ 0) (hρ : α * ρ₀ = 2 / a ^ 2) (p : Vec (3 + 1)) :
    Einstein 0 (esuV (n := 3) a) (esuT a ρ₀) (1 / a ^ 2) α p := by
  have h := esu_einstein (n := 3) (α := α) (ρ₀ := ρ₀) ha (by rw [hρ]; norm_num) p
  have e : ((3 : ℕ) - 1 : ℝ) * ((3 : ℕ) - 2 : ℝ) / (2 * a ^ 2) = 1 / a ^ 2 := by
    norm_num; field_simp
  rw [e] at h
  exact h

variable {Vx L S ι : Type*} [DecidableEq Vx] [Fintype L] [DecidableEq L] [Fintype S]
  [DecidableEq S] [Fintype ι] [DecidableEq ι]

/-- **THEOREM** (the time–time equation with matter, from link counts). In the Einstein static
universe at any point, with the exchange ball's matter its dust in the static frame, the links of
the static frame's ball counting spheres of the slice `K = 1/a²` (the round 3-sphere of radius `a`)
and the reference's those of `K'`, and `BallModularEnergy` and stationarity in that frame:
`|3/a² − 3K' − α (ρ₀ + X)| ≤ tol/(4πℓ⁴/15)`. -/
theorem esu_time_time (B : ExchangeBall 4 Vx L S ι) {a ρ₀ K' τ : ℝ} {p : Vec (3 + 1)}
    (hT : B.stress = frameT 0 (esuV (n := 3) a) (esuT a ρ₀) p)
    (hK : 16 * |1 / a ^ 2| * B.ℓ ^ 2 ≤ 1) (hK' : 16 * |K'| * B.ℓ ^ 2 ≤ 1)
    (hu : B.SphereCountedIn (1 / a ^ 2) τ (basisVec (0 : Fin 4))) (h0 : B.ReferenceCounted K' τ)
    (hM : B.deltaK (basisVec 0) = areaDeficitCoefficient 4 B.ℓ *
      (basisVec (0 : Fin 4) ⬝ᵥ (B.stress *ᵥ basisVec 0) + B.X))
    (hEq : B.deltaS_area (basisVec 0) + B.deltaS_matter (basisVec 0) = 0) :
    |3 * (1 / a ^ 2) - 3 * K' - α B * (ρ₀ + B.X)| ≤
      ExchangeBall.tol (1 / a ^ 2) K' τ B.ℓ / (4 * Real.pi * B.ℓ ^ 4 / 15) := by
  have hb := sphere_frame_bound B hK hK' hu h0 hM hEq
  rwa [quad_e0, hT, esu_frameT_00] at hb

/-- **THEOREM** (what the link route fixes in the Einstein static universe). With AF's dust
`α ρ₀ = 2/a²` (`α = 8πG`, `G = a_link/(4ħE)`), Einstein's equation holds at `p` with `Λ = 1/a²`,
and the link route of `esu_time_time` says `|1/a² − (3K' + αX)| ≤ tol/(4πℓ⁴/15)`: it fixes the
combination `3K' + αX` to be AF's `Λ`; `K'` and `X` enter only through it. -/
theorem esu_link_lambda (B : ExchangeBall 4 Vx L S ι) {a ρ₀ K' τ : ℝ} (ha : a ≠ 0)
    {p : Vec (3 + 1)} (hρ : α B * ρ₀ = 2 / a ^ 2)
    (hT : B.stress = frameT 0 (esuV (n := 3) a) (esuT a ρ₀) p)
    (hK : 16 * |1 / a ^ 2| * B.ℓ ^ 2 ≤ 1) (hK' : 16 * |K'| * B.ℓ ^ 2 ≤ 1)
    (hu : B.SphereCountedIn (1 / a ^ 2) τ (basisVec (0 : Fin 4))) (h0 : B.ReferenceCounted K' τ)
    (hM : B.deltaK (basisVec 0) = areaDeficitCoefficient 4 B.ℓ *
      (basisVec (0 : Fin 4) ⬝ᵥ (B.stress *ᵥ basisVec 0) + B.X))
    (hEq : B.deltaS_area (basisVec 0) + B.deltaS_matter (basisVec 0) = 0) :
    Einstein 0 (esuV (n := 3) a) (esuT a ρ₀) (1 / a ^ 2) (α B) p ∧
      |1 / a ^ 2 - (3 * K' + α B * B.X)| ≤
        ExchangeBall.tol (1 / a ^ 2) K' τ B.ℓ / (4 * Real.pi * B.ℓ ^ 4 / 15) := by
  have hE := esu_einstein_three ha hρ p
  exact ⟨hE, links_meet_einstein B (map_zero _) (D0_esuV a) (esu_scalarH_six ha p) hE hT hK hK'
    hu h0 hM hEq⟩

theorem lapH_one (V : Scalar (3 + 1)) (p : Vec (3 + 1)) : lapH (0 : Scalar (3 + 1)) V p = 0 := by
  have hl : StaticEinstein.lapse (0 : Scalar (3 + 1)) = C 1 := by
    apply Subtype.ext; funext x
    change Real.exp (1 * (0 : ℝ)) = 1
    simp
  simp [lapH, hl]

/-- **THEOREM** (links and counts together fix `ρ₀` and `Λ`). In the Einstein static universe, with
`ρ₀` free: if the link route of `esu_time_time` holds and the count ratio's equation (`LapseEqH`,
here `N = 1`) holds at `p` with `Λ = 3K' + αX`, then
`|α ρ₀ − 2/a²| ≤ (2/3) tol/(4πℓ⁴/15)` and `|(3K' + αX) − 1/a²| ≤ (1/3) tol/(4πℓ⁴/15)`: the link
route fixes `3K − αρ₀ − Λ`, the uniform count ratio fixes `αρ₀ = 2Λ`, and together they give AF's
values. -/
theorem esu_links_and_counts (B : ExchangeBall 4 Vx L S ι) {a ρ₀ K' τ : ℝ} {p : Vec (3 + 1)}
    (hT : B.stress = frameT 0 (esuV (n := 3) a) (esuT a ρ₀) p)
    (hK : 16 * |1 / a ^ 2| * B.ℓ ^ 2 ≤ 1) (hK' : 16 * |K'| * B.ℓ ^ 2 ≤ 1)
    (hu : B.SphereCountedIn (1 / a ^ 2) τ (basisVec (0 : Fin 4))) (h0 : B.ReferenceCounted K' τ)
    (hM : B.deltaK (basisVec 0) = areaDeficitCoefficient 4 B.ℓ *
      (basisVec (0 : Fin 4) ⬝ᵥ (B.stress *ᵥ basisVec 0) + B.X))
    (hEq : B.deltaS_area (basisVec 0) + B.deltaS_matter (basisVec 0) = 0)
    (hL : LapseEqH 0 (esuV (n := 3) a) (esuT a ρ₀) (3 * K' + α B * B.X) (α B) p) :
    |α B * ρ₀ - 2 / a ^ 2| ≤
        2 / 3 * (ExchangeBall.tol (1 / a ^ 2) K' τ B.ℓ / (4 * Real.pi * B.ℓ ^ 4 / 15)) ∧
      |(3 * K' + α B * B.X) - 1 / a ^ 2| ≤
        1 / 3 * (ExchangeBall.tol (1 / a ^ 2) K' τ B.ℓ / (4 * Real.pi * B.ℓ ^ 4 / 15)) := by
  have hb := esu_time_time B hT hK hK' hu h0 hM hEq
  rw [LapseEqH, lapH_one, esuT, rho_fluid, trS_fluid, ev_C, StaticEinstein.ev_lapse] at hL
  simp only [map_zero, Real.exp_zero] at hL
  have hc : α B * ρ₀ = 2 * (3 * K' + α B * B.X) := by push_cast at hL; linarith
  set ε := ExchangeBall.tol (1 / a ^ 2) K' τ B.ℓ / (4 * Real.pi * B.ℓ ^ 4 / 15)
  have e : 3 * (1 / a ^ 2) - 3 * K' - α B * (ρ₀ + B.X) =
      3 * (1 / a ^ 2 - (3 * K' + α B * B.X)) := by linear_combination (-1 : ℝ) * hc
  rw [e, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3)] at hb
  have h1 : |1 / a ^ 2 - (3 * K' + α B * B.X)| ≤ ε / 3 := by
    rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 3)]; linarith
  refine ⟨?_, ?_⟩
  · have e2 : α B * ρ₀ - 2 / a ^ 2 = -2 * (1 / a ^ 2 - (3 * K' + α B * B.X)) := by
      rw [hc]; ring
    rw [e2, abs_mul, abs_neg, abs_two]; linarith
  · rw [abs_sub_comm]; linarith

end ESU

/-! ## §6 Other rest frames -/

section Frames

variable {Vx L S ι : Type*} [DecidableEq Vx] [Fintype L] [DecidableEq L] [Fintype S]
  [DecidableEq S] [Fintype ι] [DecidableEq ι]

/-- **THEOREM** (one slice counted in two frames). If in rest frames `u` and `v` the links count
spheres of the same slice `K` (reference `K'`), with `BallModularEnergy` and stationarity in both,
then `|α (T(u, u) − T(v, v))| ≤ 2 tol/(4πℓ⁴/15)`. -/
theorem two_frames (B : ExchangeBall 4 Vx L S ι) {K K' τ : ℝ}
    (hK : 16 * |K| * B.ℓ ^ 2 ≤ 1) (hK' : 16 * |K'| * B.ℓ ^ 2 ≤ 1) {u v : Fin 4 → ℝ}
    (hu : B.SphereCountedIn K τ u) (hv : B.SphereCountedIn K τ v) (h0 : B.ReferenceCounted K' τ)
    (hMu : B.deltaK u = areaDeficitCoefficient 4 B.ℓ * (u ⬝ᵥ (B.stress *ᵥ u) + B.X))
    (hMv : B.deltaK v = areaDeficitCoefficient 4 B.ℓ * (v ⬝ᵥ (B.stress *ᵥ v) + B.X))
    (hEu : B.deltaS_area u + B.deltaS_matter u = 0)
    (hEv : B.deltaS_area v + B.deltaS_matter v = 0) :
    |α B * (u ⬝ᵥ (B.stress *ᵥ u) - v ⬝ᵥ (B.stress *ᵥ v))| ≤
      2 * (ExchangeBall.tol K K' τ B.ℓ / (4 * Real.pi * B.ℓ ^ 4 / 15)) := by
  have bu := abs_le.1 (sphere_frame_bound B hK hK' hu h0 hMu hEu)
  have bv := abs_le.1 (sphere_frame_bound B hK hK' hv h0 hMv hEv)
  rw [abs_le]; constructor <;> nlinarith [bu.1, bu.2, bv.1, bv.2]

theorem quad_dust {d : ℕ} [NeZero d] (r : ℝ) (u : Fin d → ℝ) :
    u ⬝ᵥ ((Matrix.of fun b c : Fin d => r * δ b 0 * δ c 0) *ᵥ u) = r * u 0 ^ 2 := by
  simp only [dotProduct, mulVec, Matrix.of_apply]
  rw [Finset.sum_eq_single 0]
  · rw [Finset.sum_eq_single 0]
    · simp; ring
    · intro c _ hc; simp [δ_ne hc]
    · simp
  · intro b _ hb
    simp [δ_ne hb]
  · simp

/-- The spatial part of a rest frame: `(u⁰)² − 1 = Σᵢ uᵢ²`. -/
theorem restFrame_spatial {u : Fin 4 → ℝ} (hu : IsRestFrame u) :
    u 0 ^ 2 - 1 = u 1 ^ 2 + u 2 ^ 2 + u 3 ^ 2 := by
  have h := hu.1
  simp only [IsUnitTimelike, minkowskiForm, Unification.Jacobson.minkowskiMatrix, dotProduct,
    mulVec, Matrix.diagonal_apply, Fin.sum_univ_four] at h
  simp at h
  linarith

/-- **THEOREM** (the Einstein static universe in every rest frame). With `α ρ₀ = 2/a²`, at every
point and in every rest frame `u`: `G(u, u) = 2(u⁰)²/a² + 1/a² = 3/a² + (2/a²) Σᵢ uᵢ²` and
`T(u, u) = ρ₀ (u⁰)²`. So `G(u, u) − λ − α (T(u, u) + X) = 1/a² − (λ + αX)` in every frame: Einstein's
frame equation holds in all frames at once exactly when `λ + αX = 1/a²`. -/
theorem esu_every_frame {a α ρ₀ : ℝ} (ha : a ≠ 0) (hρ : α * ρ₀ = 2 / a ^ 2) (p : Vec (3 + 1))
    {u : Fin 4 → ℝ} (hu : IsRestFrame u) (lam X : ℝ) :
    u ⬝ᵥ (frameEin 0 (esuV (n := 3) a) p *ᵥ u) = 3 * (1 / a ^ 2) + 2 / a ^ 2 * (u 0 ^ 2 - 1) ∧
      u ⬝ᵥ (frameT 0 (esuV (n := 3) a) (esuT a ρ₀) p *ᵥ u) = ρ₀ * u 0 ^ 2 ∧
      u ⬝ᵥ (frameEin 0 (esuV (n := 3) a) p *ᵥ u) - lam -
          α * (u ⬝ᵥ (frameT 0 (esuV (n := 3) a) (esuT a ρ₀) p *ᵥ u) + X) =
        1 / a ^ 2 - (lam + α * X) := by
  have hT : frameT 0 (esuV (n := 3) a) (esuT a ρ₀) p =
      Matrix.of fun b c : Fin 4 => ρ₀ * δ b 0 * δ c 0 := by
    ext b c; rw [esuT, frameT_fluid]; simp
  have hTq : u ⬝ᵥ (frameT 0 (esuV (n := 3) a) (esuT a ρ₀) p *ᵥ u) = ρ₀ * u 0 ^ 2 := by
    rw [hT]; exact quad_dust ρ₀ u
  have hG := frameEin_of_einstein (esu_einstein_three ha hρ p)
  have hη : minkowskiForm u u = -1 := hu.1
  have hGq : u ⬝ᵥ (frameEin 0 (esuV (n := 3) a) p *ᵥ u) = α * (ρ₀ * u 0 ^ 2) + 1 / a ^ 2 := by
    rw [hG, Matrix.sub_mulVec, dotProduct_sub, Matrix.smul_mulVec, Matrix.smul_mulVec,
      dotProduct_smul, dotProduct_smul, hTq]
    rw [minkowskiForm] at hη
    rw [hη, smul_eq_mul, smul_eq_mul]; ring
  refine ⟨?_, hTq, ?_⟩
  · rw [hGq, show α * (ρ₀ * u 0 ^ 2) = α * ρ₀ * u 0 ^ 2 by ring, hρ]; ring
  · rw [hGq, hTq]; ring

/-- **THEOREM** (constant-curvature counts in a boosted frame). In the Einstein static universe with
`α ρ₀ = 2/a²`, if the links count spheres of the round slice `K = 1/a²` both in the static frame and
in a rest frame `u` (reference `K'`), with `BallModularEnergy` and stationarity in both, then
`(2/a²) ((u⁰)² − 1) ≤ 2 tol/(4πℓ⁴/15)`, with `(u⁰)² − 1 = Σᵢ uᵢ²` (`restFrame_spatial`). A frame
boosted by more than the link granularity allows cannot have constant-curvature sphere counts: the
needed deficit is `G(u, u) = 3/a² + (2/a²) Σᵢ uᵢ²` (`esu_every_frame`), not `3/a²`. -/
theorem esu_boosted_counts (B : ExchangeBall 4 Vx L S ι) {a ρ₀ K' τ : ℝ} {p : Vec (3 + 1)}
    (hρ : α B * ρ₀ = 2 / a ^ 2)
    (hT : B.stress = frameT 0 (esuV (n := 3) a) (esuT a ρ₀) p)
    (hK : 16 * |1 / a ^ 2| * B.ℓ ^ 2 ≤ 1) (hK' : 16 * |K'| * B.ℓ ^ 2 ≤ 1) {u : Fin 4 → ℝ}
    (hu : B.SphereCountedIn (1 / a ^ 2) τ u)
    (he : B.SphereCountedIn (1 / a ^ 2) τ (basisVec (0 : Fin 4))) (h0 : B.ReferenceCounted K' τ)
    (hMu : B.deltaK u = areaDeficitCoefficient 4 B.ℓ * (u ⬝ᵥ (B.stress *ᵥ u) + B.X))
    (hMe : B.deltaK (basisVec 0) = areaDeficitCoefficient 4 B.ℓ *
      (basisVec (0 : Fin 4) ⬝ᵥ (B.stress *ᵥ basisVec 0) + B.X))
    (hEu : B.deltaS_area u + B.deltaS_matter u = 0)
    (hEe : B.deltaS_area (basisVec 0) + B.deltaS_matter (basisVec 0) = 0) :
    2 / a ^ 2 * (u 0 ^ 2 - 1) ≤
      2 * (ExchangeBall.tol (1 / a ^ 2) K' τ B.ℓ / (4 * Real.pi * B.ℓ ^ 4 / 15)) := by
  have h := two_frames B hK hK' hu he h0 hMu hMe hEu hEe
  have hTq : u ⬝ᵥ (B.stress *ᵥ u) = ρ₀ * u 0 ^ 2 := by
    rw [hT]
    have : frameT 0 (esuV (n := 3) a) (esuT a ρ₀) p =
        Matrix.of fun b c : Fin 4 => ρ₀ * δ b 0 * δ c 0 := by
      ext b c; rw [esuT, frameT_fluid]; simp
    rw [this]; exact quad_dust ρ₀ u
  rw [hTq, quad_e0, hT, esu_frameT_00] at h
  have e : α B * (ρ₀ * u 0 ^ 2 - ρ₀) = 2 / a ^ 2 * (u 0 ^ 2 - 1) := by
    rw [show α B * (ρ₀ * u 0 ^ 2 - ρ₀) = α B * ρ₀ * (u 0 ^ 2 - 1) by ring, hρ]
  rw [e] at h
  exact (le_abs_self _).trans h

end Frames

end

end Unification.RegistrationCore.LinkHamiltonian

#print axioms Unification.RegistrationCore.LinkHamiltonian.scale
#print axioms Unification.RegistrationCore.LinkHamiltonian.scale_pos
#print axioms Unification.RegistrationCore.LinkHamiltonian.frame
#print axioms Unification.RegistrationCore.LinkHamiltonian.exp_two
#print axioms Unification.RegistrationCore.LinkHamiltonian.frame_metric
#print axioms Unification.RegistrationCore.LinkHamiltonian.frameEin
#print axioms Unification.RegistrationCore.LinkHamiltonian.frameT
#print axioms Unification.RegistrationCore.LinkHamiltonian.scale_zero
#print axioms Unification.RegistrationCore.LinkHamiltonian.frameEin_00
#print axioms Unification.RegistrationCore.LinkHamiltonian.frameT_00
#print axioms Unification.RegistrationCore.LinkHamiltonian.quad_e0
#print axioms Unification.RegistrationCore.LinkHamiltonian.SliceJet
#print axioms Unification.RegistrationCore.LinkHamiltonian.scalarH_of_jet
#print axioms Unification.RegistrationCore.LinkHamiltonian.jetV
#print axioms Unification.RegistrationCore.LinkHamiltonian.D0_jetV
#print axioms Unification.RegistrationCore.LinkHamiltonian.jetV_jet
#print axioms Unification.RegistrationCore.LinkHamiltonian.G00_of_slice
#print axioms Unification.RegistrationCore.LinkHamiltonian.scalarH_six
#print axioms Unification.RegistrationCore.LinkHamiltonian.esu_scalarH_six
#print axioms Unification.RegistrationCore.LinkHamiltonian.α
#print axioms Unification.RegistrationCore.LinkHamiltonian.time_time_static
#print axioms Unification.RegistrationCore.LinkHamiltonian.deltaA_balance
#print axioms Unification.RegistrationCore.LinkHamiltonian.sphere_frame_bound
#print axioms Unification.RegistrationCore.LinkHamiltonian.hamiltonian_from_links
#print axioms Unification.RegistrationCore.LinkHamiltonian.links_meet_einstein
#print axioms Unification.RegistrationCore.LinkHamiltonian.frameT_fluid
#print axioms Unification.RegistrationCore.LinkHamiltonian.einC_lam
#print axioms Unification.RegistrationCore.LinkHamiltonian.frameEin_of_einstein
#print axioms Unification.RegistrationCore.LinkHamiltonian.esuT
#print axioms Unification.RegistrationCore.LinkHamiltonian.esu_frameT_00
#print axioms Unification.RegistrationCore.LinkHamiltonian.esu_G00
#print axioms Unification.RegistrationCore.LinkHamiltonian.esu_einstein_three
#print axioms Unification.RegistrationCore.LinkHamiltonian.esu_time_time
#print axioms Unification.RegistrationCore.LinkHamiltonian.esu_link_lambda
#print axioms Unification.RegistrationCore.LinkHamiltonian.lapH_one
#print axioms Unification.RegistrationCore.LinkHamiltonian.esu_links_and_counts
#print axioms Unification.RegistrationCore.LinkHamiltonian.two_frames
#print axioms Unification.RegistrationCore.LinkHamiltonian.quad_dust
#print axioms Unification.RegistrationCore.LinkHamiltonian.restFrame_spatial
#print axioms Unification.RegistrationCore.LinkHamiltonian.esu_every_frame
#print axioms Unification.RegistrationCore.LinkHamiltonian.esu_boosted_counts
