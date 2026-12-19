import Unification.RegistrationHeat.CutEquilibrium
import Unification.RegistrationHeat.UnboundedModes

/-!
# The fold as a commitment about the whole, with every finite cut provably short of it

Section AS of `docs/REGISTRATION_HEAT.md`. Rung: the whole, stated as the limit of a sequence of
finite cuts (`ExchangeBall`s on finite index types); the geometry at one point (matrices on
`Fin d`), as in `CutEquilibrium`.

**DRAFT COMMITMENT (lead), not an author premise.** "A fold locks energy out of exchange. Seen as a
record the locked energy is information; seen as an order it is synchronisation, time; seen as
geometry the exchange that remains is short by exactly what was locked." Only the geometric face is
formalised here, and only at the level of the whole: no cut is asked to carry it.

**§1. One cut, with its defects carried explicitly.** For an `ExchangeBall` `B`, the *misfit* of its
link count against Jacobson's deficit formula and the *defect* of its equilibrium are named
(`misfit`, `defect`). `frame_identity` (THEOREM, an identity, under `BallModularEnergy` only): in
every rest frame
`(G − αT)(u,u) − (λ + αX) = misfit u / coef − defect u / (η coef)`, `α = 8πG`, `G = a/(4ħE)`.
`einstein_with_defects` generalises `einstein_within_links`: misfit within `τ` and defect within `e`
in every frame give Einstein's equation exactly with `Λ` within `τ/coef + e/(η coef)` of `λ + αX`.

**§2. The finite cut's capacity.** `linkGain_abs_le` (THEOREM): `|linkGain u| ≤ |L|` in every
frame, because the link set is finite. Hence `curvature_vacuum_of_linkDeficit` (THEOREM, the
link-side wall for `ExchangeBall`): one cut whose misfit is bounded over all rest frames, by any
`τ`, has `G + λ g ∝ g`. `defect_ge`, `misfit_ge` (THEOREM): explicit lower bounds, the matter's
demand less the cut's whole link capacity `E |L|`.

**§3. The whole** (`FoldedWhole`): a sequence of cuts sharing one `G_ab`, `T_ab`, `ħ` and one
entanglement per area `η = E/a` (so one `G_N`); `ℓ`, `λ`, `X`, the graphs and the matter sectors may
vary with the cut. The commitment is stated only in the limit, frame by frame:
* `counted`: in every rest frame `misfit_n(u) / coef_n → 0`;
* `locks`: in every rest frame `defect_n(u) / coef_n → 0` (the exchange short by exactly what was
  locked, in the limit; no cut need satisfy it);
* `energy`: `BallModularEnergy` for every cut (the existing named hypothesis, unchanged).
With `ℓ` shared the normalisation by `coef_n` is a constant factor (`locks_of_shared_ℓ`).

`FoldedWhole.einstein` (THEOREM): `G + Λ g = 8πG T` exactly, and `λ_n + 8πG X_n → Λ`: the limit
exists as part of the conclusion, not as a hypothesis.

**§4. No finite cut carries it.** For `T` not a multiple of `g`:
* `finite_cut_short` (THEOREM): no cut satisfies `Equilibrium` and `ExactLinkDeficit` (from
  `exact_link_deficit_stress`);
* `no_cut_counted` (THEOREM): no cut satisfies `LinkDeficit τ` for any `τ`, so `counted` cannot be
  replaced by a uniform bound on each cut (the wall of §2 with the whole's equation);
* `cut_defect_unbounded`, `cut_misfit_unbounded` (THEOREM): every cut's defect and misfit exceed any
  bound in some rest frame; the convergence of `locks` and `counted` is frame by frame and never
  uniform;
* `capacity_tendsto` (THEOREM): the cuts' link capacity per deficit coefficient `E_n |L_n| / coef_n`
  tends to infinity.

**§5. Consistency, vacuum.** `flatWhole` (THEOREM-by-construction): a `FoldedWhole` for flat
space with `T = 0`, every cut the same one-link ball.

**§6. Consistency, matter.** `matterWhole` (THEOREM-by-construction): for every symmetric `T`, a
`FoldedWhole` with stress `T` and `G = 2πT` (`ħ = η = 1`, so `8πG_N = 2π`, `Λ = 0`).
`exists_matter_whole`: one with `T` dust, not a multiple of `g` (`dust_not_vacuum`). Its cuts have
what §4 says they must: `2M_n` links with `M_n E_n ≥ n`, so the capacity per coefficient grows
without bound, and links of entanglement `E_n = H(1/(n + 2)) → 0` at fixed area per entanglement,
so one link's rounding vanishes against the deficit. Each frame's link count is the deficit formula
rounded to whole links and clamped to the cut's `M_n` (`target`); for a fixed frame the clamp is
inactive once `n ≥ coef |2πT(u,u)| + 1` (`matterCut_misfit_le`). The matter sector is one two-level
system for every cut. What the witness is and is not: it is an inhabitant of the structure; the
link graphs are chosen per frame to fit (as `ExchangeBall` allows; section AU,
`GeometricWhole.geometricWhole`, reads them off a geometry's slices instead), and the matter's variations are first-order directions
`δm (coef T(u,u))`, unbounded over frames and realised as states only near `ε = 0`. AD's
`finite_charge_forces_vacuum` concerns variations realised as states in every frame; for those the
matter sector must grow too (AH's `carries_frames`, AM's `every_frame`), which is not built here.
-/

namespace Unification.RegistrationCore.FoldCommitment

open MeasurementAsErasure Matrix Filter Topology
open Unification.RegistrationCore.ModularFlow
open Unification.RegistrationCore.CutEntropy
open Unification.RegistrationCore.CutEquilibrium
open Unification.EntanglementEquilibrium
open Unification.Jacobson (minkowskiMatrix minkowskiForm basisVec minkowskiMatrix_isSymm)

noncomputable section

/-! ## §1. One cut, with its defects carried explicitly -/

section Cut

variable {d : ℕ} {V L S ι : Type*} [DecidableEq V] [Fintype L] [DecidableEq L] [Fintype S]
  [DecidableEq S] [Fintype ι] [DecidableEq ι] (B : ExchangeBall d V L S ι)

/-- The coupling `α = 8πG`, `G = 1/(4ħη)`, of one cut. -/
abbrev coupling : ℝ := 8 * Real.pi * Unification.Jacobson.newtonG B.ħ B.η

/-- The deficit coefficient `coef = Ω_{d−2} ℓ^d/(d² − 1)` of one cut. -/
abbrev coef : ℝ := areaDeficitCoefficient d B.ℓ

/-- The misfit of the cut's link-count area against Jacobson's deficit formula in frame `u`:
`δA + coef (G + λ g)(u,u)`. `ExactLinkDeficit` is `misfit = 0`, `LinkDeficit τ` is `|misfit| ≤ τ`,
in every rest frame. -/
def misfit (u : Fin d → ℝ) : ℝ := B.deltaA u + coef B * B.curvQuad u

/-- The defect of the cut's equilibrium in frame `u`: `δS_area + δS_matter`. `Equilibrium` is
`defect = 0` in every rest frame. -/
def defect (u : Fin d → ℝ) : ℝ := B.deltaS_area u + B.deltaS_matter u

theorem coupling_pos : 0 < coupling B := by
  have := B.η_pos; have := B.ħ_pos
  simp only [coupling, Unification.Jacobson.newtonG]; positivity

theorem coupling_mul_η : coupling B * B.η = 2 * Real.pi / B.ħ := by
  simp only [coupling, Unification.Jacobson.newtonG]
  field_simp [B.η_pos.ne', B.ħ_pos.ne']
  ring

theorem restFrame_norm {u : Fin d → ℝ} (hu : IsRestFrame u) :
    u ⬝ᵥ (minkowskiMatrix d *ᵥ u) = -1 := hu.1

/-- **THEOREM** (the defect under `BallModularEnergy`).
`defect u = η δA + (2π/ħ) coef (T(u,u) + X)`. -/
theorem defect_eq (hK : B.BallModularEnergy) {u : Fin d → ℝ} (hu : IsRestFrame u) :
    defect B u = B.η * B.deltaA u + 2 * Real.pi / B.ħ * (coef B * (u ⬝ᵥ (B.stress *ᵥ u) + B.X)) := by
  rw [defect, B.deltaS_area_eq, B.deltaS_matter_eq, hK u hu]

/-- **THEOREM** (the frame identity). Under `BallModularEnergy`, in every rest frame,
`(G − αT)(u,u) − (λ + αX) = misfit u / coef − defect u / (η coef)`. An identity: no equilibrium
and no deficit formula is assumed. -/
theorem frame_identity (hd : 2 ≤ d) (hK : B.BallModularEnergy) {u : Fin d → ℝ}
    (hu : IsRestFrame u) :
    u ⬝ᵥ ((B.einstein - coupling B • B.stress) *ᵥ u) - (B.referenceCurvature + coupling B * B.X) =
      misfit B u / coef B - defect B u / (B.η * coef B) := by
  have hc : 0 < coef B := areaDeficitCoefficient_pos hd B.ℓ_pos
  have hη := B.η_pos
  rw [defect_eq B hK hu, ← coupling_mul_η, misfit]
  have hq : B.curvQuad u = u ⬝ᵥ (B.einstein *ᵥ u) - B.referenceCurvature := by
    rw [ExchangeBall.curvQuad, Matrix.add_mulVec, dotProduct_add, Matrix.smul_mulVec,
      dotProduct_smul, restFrame_norm hu, smul_eq_mul]
    ring
  rw [hq, Matrix.sub_mulVec, dotProduct_sub, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
  field_simp
  ring

/-- **THEOREM** (Einstein's equation with both defects carried, generalising
`einstein_within_links`). If in every rest frame the misfit is within `τ` and the defect within
`e`, then `G + Λ g = 8πG T` exactly, with `|Λ − (λ + 8πG X)| ≤ τ/coef + e/(η coef)`. -/
theorem einstein_with_defects (hd : 2 ≤ d) (hK : B.BallModularEnergy) {τ e : ℝ}
    (hτ : ∀ u, IsRestFrame u → |misfit B u| ≤ τ) (he : ∀ u, IsRestFrame u → |defect B u| ≤ e) :
    ∃ Λ : ℝ, B.einstein + Λ • minkowskiMatrix d = coupling B • B.stress ∧
      |Λ - (B.referenceCurvature + coupling B * B.X)| ≤ τ / coef B + e / (B.η * coef B) := by
  have hc : 0 < coef B := areaDeficitCoefficient_pos hd B.ℓ_pos
  have hηc : 0 < B.η * coef B := mul_pos B.η_pos hc
  set M := B.einstein - coupling B • B.stress with hM
  have hMs : M.IsSymm := by
    rw [hM, Matrix.IsSymm, Matrix.transpose_sub, Matrix.transpose_smul, B.einstein_symm.eq,
      B.stress_symm.eq]
  set c := B.referenceCurvature + coupling B * B.X
  have hfr : ∀ u, IsRestFrame u → |u ⬝ᵥ (M *ᵥ u) - c| ≤ τ / coef B + e / (B.η * coef B) := by
    intro u hu
    rw [frame_identity B hd hK hu]
    calc |misfit B u / coef B - defect B u / (B.η * coef B)|
        ≤ |misfit B u / coef B| + |defect B u / (B.η * coef B)| := abs_sub _ _
      _ = |misfit B u| / coef B + |defect B u| / (B.η * coef B) := by
          rw [abs_div, abs_div, abs_of_pos hc, abs_of_pos hηc]
      _ ≤ τ / coef B + e / (B.η * coef B) := by
          gcongr
          · exact hτ u hu
          · exact he u hu
  set N := M + c • minkowskiMatrix d with hN
  have hNs : N.IsSymm := by
    rw [hN, Matrix.IsSymm, Matrix.transpose_add, Matrix.transpose_smul, hMs.eq,
      (minkowskiMatrix_isSymm d).eq]
  have hNq : ∀ u, IsRestFrame u → u ⬝ᵥ (N *ᵥ u) = u ⬝ᵥ (M *ᵥ u) - c := by
    intro u hu
    rw [hN, Matrix.add_mulVec, dotProduct_add, Matrix.smul_mulVec, dotProduct_smul,
      restFrame_norm hu, smul_eq_mul]
    ring
  have hNb := symm_eq_smul_of_restFrame_bounded hd N hNs (τ / coef B + e / (B.η * coef B))
    fun u hu => by rw [hNq u hu]; exact hfr u hu
  set k := N (z0 hd) (z0 hd)
  refine ⟨c + k, ?_, ?_⟩
  · -- `M + c g = −k g`, so `G + (c + k) g = αT`
    have h1 : B.einstein - coupling B • B.stress + c • minkowskiMatrix d =
        (-k) • minkowskiMatrix d := hNb
    have h2 : B.einstein + (c + k) • minkowskiMatrix d =
        (B.einstein - coupling B • B.stress + c • minkowskiMatrix d) + k • minkowskiMatrix d +
          coupling B • B.stress := by
      rw [add_smul]; abel
    rw [h2, h1, neg_smul]; abel
  · have h := hfr _ (isRestFrame_time hd)
    have e0 : basisVec (z0 hd) ⬝ᵥ (N *ᵥ basisVec (z0 hd)) =
        basisVec (z0 hd) ⬝ᵥ (M *ᵥ basisVec (z0 hd)) - c := hNq _ (isRestFrame_time hd)
    rw [Unification.Jacobson.basisVec_dotProduct_mulVec] at e0
    have : c + k - c = basisVec (z0 hd) ⬝ᵥ (M *ᵥ basisVec (z0 hd)) - c := by
      rw [show c + k - c = k by ring]; exact e0
    rw [this]
    exact h

end Cut

/-! ## §2. The finite cut's capacity: the link set is finite -/

section Capacity

variable {d : ℕ} {V L S ι : Type*} [DecidableEq V] [Fintype L] [DecidableEq L] [Fintype S]
  [DecidableEq S] [Fintype ι] [DecidableEq ι] (B : ExchangeBall d V L S ι)

/-- **THEOREM** (the finite link set caps the link gain). In every frame `|linkGain u| ≤ |L|`:
both regions cut at most every link. -/
theorem linkGain_abs_le (u : Fin d → ℝ) : |(B.linkGain u : ℝ)| ≤ Fintype.card L := by
  have h1 : ((B.graph u).cutLinks (B.ball u)).card ≤ Fintype.card L := Finset.card_le_univ _
  have h2 : (B.graph₀.cutLinks B.ball₀).card ≤ Fintype.card L := Finset.card_le_univ _
  rw [ExchangeBall.linkGain, abs_le]
  push_cast
  constructor
  · have : (0 : ℝ) ≤ ((B.graph u).cutLinks (B.ball u)).card := Nat.cast_nonneg _
    have : ((B.graph₀.cutLinks B.ball₀).card : ℝ) ≤ Fintype.card L := by exact_mod_cast h2
    linarith
  · have : (0 : ℝ) ≤ (B.graph₀.cutLinks B.ball₀).card := Nat.cast_nonneg _
    have : (((B.graph u).cutLinks (B.ball u)).card : ℝ) ≤ Fintype.card L := by exact_mod_cast h1
    linarith

/-- **THEOREM**. `|δA u| ≤ a |L|` in every frame. -/
theorem deltaA_abs_le (u : Fin d → ℝ) : |B.deltaA u| ≤ B.a * Fintype.card L := by
  rw [ExchangeBall.deltaA, abs_mul, abs_of_pos B.a_pos]
  exact mul_le_mul_of_nonneg_left (linkGain_abs_le B u) B.a_pos.le

/-- **THEOREM**. `|δS_area u| ≤ E |L|` in every frame: the cut's whole link capacity. -/
theorem deltaS_area_abs_le (u : Fin d → ℝ) : |B.deltaS_area u| ≤ B.E * Fintype.card L := by
  rw [B.deltaS_area_links, abs_mul, abs_of_pos B.E_pos]
  exact mul_le_mul_of_nonneg_left (linkGain_abs_le B u) B.E_pos.le

/-- **THEOREM** (the misfit's lower bound). `coef |(G + λ g)(u,u)| − a |L| ≤ |misfit u|`. -/
theorem misfit_ge (hd : 2 ≤ d) (u : Fin d → ℝ) :
    coef B * |B.curvQuad u| - B.a * Fintype.card L ≤ |misfit B u| := by
  have hc := deltaA_abs_le B u
  have hcoef : 0 ≤ coef B := (areaDeficitCoefficient_pos hd B.ℓ_pos).le
  have e : coef B * B.curvQuad u = misfit B u - B.deltaA u := by rw [misfit]; ring
  have : coef B * |B.curvQuad u| = |misfit B u - B.deltaA u| := by
    rw [← e, abs_mul, abs_of_nonneg hcoef]
  rw [this]
  linarith [abs_sub (misfit B u) (B.deltaA u)]

/-- **THEOREM** (the defect's lower bound). Under `BallModularEnergy`, in every rest frame,
`(2π/ħ) coef |T(u,u) + X| − E |L| ≤ |defect u|`: the entropy the locked matter asks for, less the
whole entanglement the cut's links can supply. -/
theorem defect_ge (hd : 2 ≤ d) (hK : B.BallModularEnergy) {u : Fin d → ℝ} (hu : IsRestFrame u) :
    2 * Real.pi / B.ħ * coef B * |u ⬝ᵥ (B.stress *ᵥ u) + B.X| - B.E * Fintype.card L ≤
      |defect B u| := by
  have hc : 0 < coef B := areaDeficitCoefficient_pos hd B.ℓ_pos
  have hp : 0 < 2 * Real.pi / B.ħ := by have := B.ħ_pos; positivity
  have hcap := deltaS_area_abs_le B u
  have e : 2 * Real.pi / B.ħ * (coef B * (u ⬝ᵥ (B.stress *ᵥ u) + B.X)) =
      defect B u - B.deltaS_area u := by
    rw [defect, B.deltaS_matter_eq, hK u hu]; ring
  have : 2 * Real.pi / B.ħ * coef B * |u ⬝ᵥ (B.stress *ᵥ u) + B.X| =
      |defect B u - B.deltaS_area u| := by
    rw [← e, abs_mul, abs_mul, abs_of_pos hp, abs_of_pos hc]; ring
  rw [this]
  linarith [abs_sub (defect B u) (B.deltaS_area u)]

/-- **THEOREM** (the link-side wall for one `ExchangeBall`). If the misfit is bounded over all rest
frames, by any `τ`, then `G + λ g` is a multiple of `g`: the cut's link set is finite, so its area
change is bounded in every frame, and the deficit formula then bounds `(G + λ g)(u,u)` on all rest
frames. -/
theorem curvature_vacuum_of_linkDeficit (hd : 2 ≤ d) {τ : ℝ} (hD : B.LinkDeficit τ) :
    ∃ c : ℝ, B.einstein + B.referenceCurvature • minkowskiMatrix d = c • minkowskiMatrix d := by
  have hc : 0 < coef B := areaDeficitCoefficient_pos hd B.ℓ_pos
  refine ⟨_, symm_eq_smul_of_restFrame_bounded hd _ B.curvQuad_symm
    ((τ + B.a * Fintype.card L) / coef B) fun u hu => ?_⟩
  have h1 := misfit_ge B hd u
  have h2 : |misfit B u| ≤ τ := hD u hu
  rw [le_div_iff₀ hc]
  have : coef B * |B.curvQuad u| ≤ τ + B.a * Fintype.card L := by linarith
  linarith [mul_comm (coef B) |B.curvQuad u|]

end Capacity

/-- **THEOREM** (a form that is not a multiple of the metric is unbounded on the rest frames). -/
theorem unbounded_of_not_smul {d : ℕ} (hd : 2 ≤ d) (M : Matrix (Fin d) (Fin d) ℝ) (hM : M.IsSymm)
    (hnot : ¬ ∃ c : ℝ, M = c • minkowskiMatrix d) (K : ℝ) :
    ∃ u, IsRestFrame u ∧ K < |u ⬝ᵥ (M *ᵥ u)| := by
  by_contra h
  push Not at h
  exact hnot ⟨_, symm_eq_smul_of_restFrame_bounded hd M hM K h⟩

/-! ## §3. The whole: the commitment stated only in the limit -/

/-- **DRAFT COMMITMENT (lead)**, geometric face, stated at the level of the whole. A sequence of
finite cuts `cut n` (each an `ExchangeBall` on its own finite types) sharing one Einstein tensor
`G`, one stress `T`, one `ħ` and one entanglement per area `η = E/a` (so one `G_N`). Each cut keeps
its own `ℓ`, `λ`, `X`, graphs and matter sector. The commitment is a statement about the limit
only, frame by frame:

* `counted`: in every rest frame the link-count misfit per deficit coefficient tends to `0`;
* `locks`: in every rest frame the equilibrium defect per deficit coefficient tends to `0` (the
  exchange is short by exactly what was locked, in the limit; no cut need satisfy it);
* `energy`: every cut satisfies `BallModularEnergy` (named hypothesis, section Z, unchanged).

No field asks any cut to satisfy `Equilibrium`, `ExactLinkDeficit` or `LinkDeficit τ`; §4 proves
that when `T` is not a multiple of `g` none can. -/
structure FoldedWhole (d : ℕ) (V L S ι : ℕ → Type*) [∀ n, DecidableEq (V n)] [∀ n, Fintype (L n)]
    [∀ n, DecidableEq (L n)] [∀ n, Fintype (S n)] [∀ n, DecidableEq (S n)] [∀ n, Fintype (ι n)]
    [∀ n, DecidableEq (ι n)] where
  cut : ∀ n, ExchangeBall d (V n) (L n) (S n) (ι n)
  G : Matrix (Fin d) (Fin d) ℝ
  T : Matrix (Fin d) (Fin d) ℝ
  ħ : ℝ
  η : ℝ
  G_eq : ∀ n, (cut n).einstein = G
  T_eq : ∀ n, (cut n).stress = T
  ħ_eq : ∀ n, (cut n).ħ = ħ
  η_eq : ∀ n, (cut n).η = η
  counted : ∀ u, IsRestFrame u → Tendsto (fun n => misfit (cut n) u / coef (cut n)) atTop (𝓝 0)
  locks : ∀ u, IsRestFrame u → Tendsto (fun n => defect (cut n) u / coef (cut n)) atTop (𝓝 0)
  energy : ∀ n, (cut n).BallModularEnergy

namespace FoldedWhole

variable {d : ℕ} {V L S ι : ℕ → Type*} [∀ n, DecidableEq (V n)] [∀ n, Fintype (L n)]
  [∀ n, DecidableEq (L n)] [∀ n, Fintype (S n)] [∀ n, DecidableEq (S n)] [∀ n, Fintype (ι n)]
  [∀ n, DecidableEq (ι n)] (W : FoldedWhole d V L S ι)

/-- The whole's coupling `α = 8πG`, `G = 1/(4ħη)`. -/
abbrev α : ℝ := 8 * Real.pi * Unification.Jacobson.newtonG W.ħ W.η

theorem coupling_cut (n : ℕ) : coupling (W.cut n) = W.α := by
  simp only [coupling, α, W.ħ_eq n, W.η_eq n]

theorem ħ_pos : 0 < W.ħ := W.ħ_eq 0 ▸ (W.cut 0).ħ_pos

theorem η_pos : 0 < W.η := W.η_eq 0 ▸ (W.cut 0).η_pos

theorem α_pos : 0 < W.α := W.coupling_cut 0 ▸ coupling_pos (W.cut 0)

theorem G_symm : W.G.IsSymm := W.G_eq 0 ▸ (W.cut 0).einstein_symm

theorem T_symm : W.T.IsSymm := W.T_eq 0 ▸ (W.cut 0).stress_symm

/-- The cuts' cosmological values `λ_n + 8πG X_n`. -/
def lam (n : ℕ) : ℝ := (W.cut n).referenceCurvature + W.α * (W.cut n).X

/-- **THEOREM** (frame by frame). In every rest frame `λ_n + 8πG X_n → (G − 8πG T)(u,u)`. -/
theorem lam_tendsto (hd : 2 ≤ d) {u : Fin d → ℝ} (hu : IsRestFrame u) :
    Tendsto W.lam atTop (𝓝 (u ⬝ᵥ ((W.G - W.α • W.T) *ᵥ u))) := by
  have hr : Tendsto (fun n => misfit (W.cut n) u / coef (W.cut n) -
      defect (W.cut n) u / coef (W.cut n) / W.η) atTop (𝓝 (0 - 0 / W.η)) :=
    (W.counted u hu).sub ((W.locks u hu).div_const _)
  rw [zero_div, sub_zero] at hr
  have e : ∀ n, W.lam n = u ⬝ᵥ ((W.G - W.α • W.T) *ᵥ u) -
      (misfit (W.cut n) u / coef (W.cut n) - defect (W.cut n) u / coef (W.cut n) / W.η) := by
    intro n
    have h := frame_identity (W.cut n) hd (W.energy n) hu
    rw [W.G_eq n, W.T_eq n, W.coupling_cut n, W.η_eq n] at h
    rw [lam, div_div, mul_comm (coef (W.cut n)) W.η]
    linarith
  rw [show W.lam = _ from funext e]
  simpa using (tendsto_const_nhds (x := u ⬝ᵥ ((W.G - W.α • W.T) *ᵥ u))).sub hr

/-- **THEOREM** (`FoldedWhole.einstein`: what the commitment gives). Einstein's equation holds
exactly, `G_ab + Λ g_ab = 8πG T_ab` with `G = 1/(4ħη) = a/(4ħE)`, and the cuts' cosmological values
converge to `Λ`: `λ_n + 8πG X_n → Λ`. The limit exists as part of the conclusion. -/
theorem einstein (hd : 2 ≤ d) :
    ∃ Λ : ℝ, Tendsto W.lam atTop (𝓝 Λ) ∧ W.G + Λ • minkowskiMatrix d = W.α • W.T := by
  set M := W.G - W.α • W.T with hM
  have hMs : M.IsSymm := by
    rw [hM, Matrix.IsSymm, Matrix.transpose_sub, Matrix.transpose_smul, W.G_symm.eq,
      W.T_symm.eq]
  set Λ := basisVec (z0 hd) ⬝ᵥ (M *ᵥ basisVec (z0 hd)) with hΛ
  have h0 := W.lam_tendsto hd (isRestFrame_time hd)
  refine ⟨Λ, h0, ?_⟩
  -- every rest frame sees the same value `Λ`
  have hall : ∀ u, IsRestFrame u → u ⬝ᵥ (M *ᵥ u) = Λ := fun u hu =>
    tendsto_nhds_unique (W.lam_tendsto hd hu) h0
  set N := M + Λ • minkowskiMatrix d with hN
  have hNs : N.IsSymm := by
    rw [hN, Matrix.IsSymm, Matrix.transpose_add, Matrix.transpose_smul, hMs.eq,
      (minkowskiMatrix_isSymm d).eq]
  have hNq : ∀ u, IsRestFrame u → u ⬝ᵥ (N *ᵥ u) = 0 := by
    intro u hu
    rw [hN, Matrix.add_mulVec, dotProduct_add, Matrix.smul_mulVec, dotProduct_smul,
      restFrame_norm hu, smul_eq_mul, hall u hu]
    ring
  have hNb := symm_eq_smul_of_restFrame_bounded hd N hNs 0 fun u hu => by rw [hNq u hu, abs_zero]
  have h00 : N (z0 hd) (z0 hd) = 0 := by
    have := hNq _ (isRestFrame_time hd)
    rwa [Unification.Jacobson.basisVec_dotProduct_mulVec] at this
  rw [h00, neg_zero, zero_smul, hN, hM] at hNb
  rw [← sub_eq_zero]
  rw [← hNb]
  abel

/-- **THEOREM**. With `ℓ` shared by every cut, the unnormalised form of `locks`
(`δS_area + δS_matter → 0` in every rest frame) gives the field. -/
theorem locks_of_shared_ℓ {cut : ∀ n, ExchangeBall d (V n) (L n) (S n) (ι n)} {ℓ : ℝ}
    (hℓ : ∀ n, (cut n).ℓ = ℓ) {u : Fin d → ℝ}
    (h : Tendsto (fun n => defect (cut n) u) atTop (𝓝 0)) :
    Tendsto (fun n => defect (cut n) u / coef (cut n)) atTop (𝓝 0) := by
  simp_rw [coef, hℓ]
  simpa using h.div_const (areaDeficitCoefficient d ℓ)

/-! ## §4. No finite cut carries the commitment -/

/-- **THEOREM** (`finite_cut_short`). If `T` is not a multiple of `g`, no cut of a folded whole
satisfies the commitment exactly: `Equilibrium` and `ExactLinkDeficit` in every rest frame (with
its `BallModularEnergy`). From `exact_link_deficit_stress` (section Z). -/
theorem finite_cut_short (hd : 2 ≤ d) (hT : ¬ ∃ c : ℝ, W.T = c • minkowskiMatrix d) (n : ℕ) :
    ¬ ((W.cut n).Equilibrium ∧ (W.cut n).ExactLinkDeficit) := by
  rintro ⟨hEq, hD⟩
  obtain ⟨c, hc⟩ := (W.cut n).exact_link_deficit_stress hd hD (W.energy n) hEq
  exact hT ⟨c, W.T_eq n ▸ hc⟩

/-- **THEOREM** (vacuum curvature means vacuum stress in the whole). If `G` is a multiple of `g`,
so is `T`. -/
theorem stress_vacuum_of_curvature (hd : 2 ≤ d) (h : ∃ c : ℝ, W.G = c • minkowskiMatrix d) :
    ∃ c : ℝ, W.T = c • minkowskiMatrix d := by
  obtain ⟨c, hc⟩ := h
  obtain ⟨Λ, -, hE⟩ := W.einstein hd
  refine ⟨W.α⁻¹ * (c + Λ), ?_⟩
  rw [hc, ← add_smul] at hE
  rw [mul_smul, hE, smul_smul, inv_mul_cancel₀ W.α_pos.ne', one_smul]

/-- **THEOREM** (`no_cut_counted`). If `T` is not a multiple of `g`, no cut satisfies
`LinkDeficit τ` for any `τ`: the commitment's `counted` cannot be replaced by a bound on each cut
uniform over the rest frames. The cut's link set is finite (`curvature_vacuum_of_linkDeficit`), and
the whole's equation then forces vacuum stress. -/
theorem no_cut_counted (hd : 2 ≤ d) (hT : ¬ ∃ c : ℝ, W.T = c • minkowskiMatrix d) (n : ℕ)
    (τ : ℝ) : ¬ (W.cut n).LinkDeficit τ := by
  intro hD
  obtain ⟨c, hc⟩ := curvature_vacuum_of_linkDeficit (W.cut n) hd hD
  refine hT (W.stress_vacuum_of_curvature hd ⟨c - (W.cut n).referenceCurvature, ?_⟩)
  rw [← W.G_eq n, sub_smul, ← hc]
  abel

/-- **THEOREM** (every cut's defect is unbounded over the frames). If `T` is not a multiple of `g`,
then for every cut and every bound `K` some rest frame has `|δS_area + δS_matter| > K`. The lower
bound is `defect_ge`: `(2π/ħ) coef |T(u,u) + X| − E |L|`. So `locks` converges frame by frame and
never uniformly. -/
theorem cut_defect_unbounded (hd : 2 ≤ d) (hT : ¬ ∃ c : ℝ, W.T = c • minkowskiMatrix d) (n : ℕ)
    (K : ℝ) : ∃ u, IsRestFrame u ∧ K < |defect (W.cut n) u| := by
  set B := W.cut n
  have hc : 0 < coef B := areaDeficitCoefficient_pos hd B.ℓ_pos
  have hp : 0 < 2 * Real.pi / B.ħ * coef B := by have := B.ħ_pos; positivity
  obtain ⟨u, hu, hbig⟩ := unbounded_of_not_smul hd W.T W.T_symm hT
    ((K + B.E * Fintype.card (L n)) / (2 * Real.pi / B.ħ * coef B) + |B.X|)
  refine ⟨u, hu, ?_⟩
  have h1 := defect_ge B hd (W.energy n) hu
  rw [W.T_eq n] at h1
  have h2 : |u ⬝ᵥ (W.T *ᵥ u)| - |B.X| ≤ |u ⬝ᵥ (W.T *ᵥ u) + B.X| := by
    have := abs_add_le (u ⬝ᵥ (W.T *ᵥ u) + B.X) (-B.X)
    rw [abs_neg, add_neg_cancel_right] at this; linarith
  have h3 : (K + B.E * Fintype.card (L n)) / (2 * Real.pi / B.ħ * coef B) <
      |u ⬝ᵥ (W.T *ᵥ u) + B.X| := by linarith
  rw [div_lt_iff₀ hp] at h3
  nlinarith

/-- **THEOREM** (every cut's misfit is unbounded over the frames). If `T` is not a multiple of `g`,
then for every cut and every bound `K` some rest frame has `|δA + coef (G + λ g)(u,u)| > K`. The
lower bound is `misfit_ge`: `coef |(G + λ g)(u,u)| − a |L|`. -/
theorem cut_misfit_unbounded (hd : 2 ≤ d) (hT : ¬ ∃ c : ℝ, W.T = c • minkowskiMatrix d) (n : ℕ)
    (K : ℝ) : ∃ u, IsRestFrame u ∧ K < |misfit (W.cut n) u| := by
  by_contra h
  push Not at h
  exact W.no_cut_counted hd hT n K h

/-- **THEOREM** (`capacity_tendsto`: the cuts must grow). If `T` is not a multiple of `g`, the
cuts' whole link entanglement per deficit coefficient, `E_n |L_n| / coef_n`, tends to infinity. -/
theorem capacity_tendsto (hd : 2 ≤ d) (hT : ¬ ∃ c : ℝ, W.T = c • minkowskiMatrix d) :
    Tendsto (fun n => (W.cut n).E * Fintype.card (L n) / coef (W.cut n)) atTop atTop := by
  rw [tendsto_atTop]
  intro K
  set e₀ : Fin d → ℝ := basisVec (z0 hd)
  have he₀ : IsRestFrame e₀ := isRestFrame_time hd
  set t₀ := e₀ ⬝ᵥ (W.T *ᵥ e₀)
  have hpw : 0 < 2 * Real.pi / W.ħ := by have := W.ħ_pos; positivity
  obtain ⟨u, hu, hbig⟩ := unbounded_of_not_smul hd W.T W.T_symm hT
    ((2 * K + 2) / (2 * Real.pi / W.ħ) + |t₀|)
  have hlu := (W.locks u hu).eventually (Metric.ball_mem_nhds (0 : ℝ) one_pos)
  have hl0 := (W.locks e₀ he₀).eventually (Metric.ball_mem_nhds (0 : ℝ) one_pos)
  filter_upwards [hlu, hl0] with n hn1 hn0
  set B := W.cut n
  have hc : 0 < coef B := areaDeficitCoefficient_pos hd B.ℓ_pos
  rw [dist_zero_right, Real.norm_eq_abs, abs_div,
    abs_of_pos hc] at hn1 hn0
  have hħ : B.ħ = W.ħ := W.ħ_eq n
  have g1 := defect_ge B hd (W.energy n) hu
  have g0 := defect_ge B hd (W.energy n) he₀
  rw [W.T_eq n, hħ] at g1 g0
  set p := 2 * Real.pi / W.ħ
  set cap := B.E * Fintype.card (L n)
  -- divide both lower bounds by `coef`
  have d1 : p * |u ⬝ᵥ (W.T *ᵥ u) + B.X| - cap / coef B < 1 := by
    have := (div_le_div_iff_of_pos_right hc).2 g1
    have e : (p * coef B * |u ⬝ᵥ (W.T *ᵥ u) + B.X| - cap) / coef B =
        p * |u ⬝ᵥ (W.T *ᵥ u) + B.X| - cap / coef B := by field_simp
    linarith
  have d0 : p * |t₀ + B.X| - cap / coef B < 1 := by
    have := (div_le_div_iff_of_pos_right hc).2 g0
    have e : (p * coef B * |t₀ + B.X| - cap) / coef B =
        p * |t₀ + B.X| - cap / coef B := by field_simp
    linarith
  have htri : |u ⬝ᵥ (W.T *ᵥ u)| - |t₀| ≤ |u ⬝ᵥ (W.T *ᵥ u) + B.X| + |t₀ + B.X| := by
    have h1 := abs_sub (u ⬝ᵥ (W.T *ᵥ u) + B.X) (t₀ + B.X)
    have h2 := abs_sub_abs_le_abs_sub (u ⬝ᵥ (W.T *ᵥ u)) t₀
    rw [show u ⬝ᵥ (W.T *ᵥ u) + B.X - (t₀ + B.X) = u ⬝ᵥ (W.T *ᵥ u) - t₀ by ring] at h1
    linarith
  have hb : (2 * K + 2) / p < |u ⬝ᵥ (W.T *ᵥ u)| - |t₀| := by linarith
  rw [div_lt_iff₀ hpw] at hb
  nlinarith

end FoldedWhole

/-! ## §5. Consistency: a folded whole for flat space with no matter -/

section Flat

open Unification.RegistrationCore.UnboundedModes
open Unification.RegistrationCore.FoldThermo (gibbs gibbs_faithful)

/-- One link, one site, one matter level: every rest frame sees the reference geometry and no
perturbation. `G = T = 0`, `λ = X = 0`, `ħ = 1`, links maximally entangled on `Fin 2` (`E = ln 2`),
`a = ln 2` (so `η = 1`), ball radius `ℓ`. -/
def flatCut (d : ℕ) (ℓ : ℝ) (hℓ : 0 < ℓ) : ExchangeBall d Unit Unit (Fin 2) Unit where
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
  graph₀ := ⟨fun _ _ => ()⟩
  graph := fun _ => ⟨fun _ _ => ()⟩
  ball₀ := ∅
  ball := fun _ => ∅
  ψ := fun _ => maxEntLink (Fin 2)
  ψ_pure := fun _ => maxEntLink_pure
  E := Real.log 2
  E_pos := Real.log_pos one_lt_two
  uniform := fun _ => by rw [linkEntropy_maxEnt, Fintype.card_fin]; norm_num
  a := Real.log 2
  a_pos := Real.log_pos one_lt_two
  ρ := gibbs (fun _ : Unit => (0 : ℝ)) (2 * Real.pi * 0 / 1)
  faithful := gibbs_faithful _ _
  modular := gibbsBoost (fun _ : Unit => (0 : ℝ)) one_pos 0
  modular_ħ := rfl
  δ := fun _ => 0
  fam := fun _ _ => gibbs (fun _ : Unit => (0 : ℝ)) (2 * Real.pi * 0 / 1)
  line := fun _ => Filter.Eventually.of_forall fun _ => by simp

theorem flatCut_misfit (d : ℕ) (ℓ : ℝ) (hℓ : 0 < ℓ) (u : Fin d → ℝ) :
    misfit (flatCut d ℓ hℓ) u = 0 := by
  simp [misfit, ExchangeBall.deltaA, ExchangeBall.linkGain, ExchangeBall.curvQuad, flatCut]

theorem flatCut_defect (d : ℕ) (ℓ : ℝ) (hℓ : 0 < ℓ) (u : Fin d → ℝ) :
    defect (flatCut d ℓ hℓ) u = 0 := by
  rw [defect, ExchangeBall.deltaS_area_links]
  simp [ExchangeBall.linkGain, ExchangeBall.deltaS_matter, flatCut]

theorem flatCut_energy (d : ℕ) (ℓ : ℝ) (hℓ : 0 < ℓ) : (flatCut d ℓ hℓ).BallModularEnergy := by
  intro u _
  simp [ExchangeBall.deltaK, flatCut]

/-- **THEOREM-by-construction** (consistency). A folded whole for flat space with no matter: every
cut is the same one-link ball, `G = T = 0`. Both limits hold because both defects vanish. A whole
with matter is `matterWhole` (§6). -/
def flatWhole (d : ℕ) (ℓ : ℝ) (hℓ : 0 < ℓ) :
    FoldedWhole d (fun _ => Unit) (fun _ => Unit) (fun _ => Fin 2) (fun _ => Unit) where
  cut := fun _ => flatCut d ℓ hℓ
  G := 0
  T := 0
  ħ := 1
  η := Real.log 2 / Real.log 2
  G_eq := fun _ => rfl
  T_eq := fun _ => rfl
  ħ_eq := fun _ => rfl
  η_eq := fun _ => rfl
  counted := fun u _ => by simp only [flatCut_misfit, zero_div]; exact tendsto_const_nhds
  locks := fun u _ => by simp only [flatCut_defect, zero_div]; exact tendsto_const_nhds
  energy := fun _ => flatCut_energy d ℓ hℓ

theorem flatWhole_vacuum (d : ℕ) (ℓ : ℝ) (hℓ : 0 < ℓ) : (flatWhole d ℓ hℓ).T = 0 := rfl

end Flat

/-! ## §6. A folded whole that carries any stress -/

section Matter

open Unification.RegistrationCore.UnboundedModes
open Unification.RegistrationCore.FoldThermo (gibbs gibbs_faithful prob prob_pos sum_prob ham)
open Unification.EntanglementSharedStructure (IsPureState)
open scoped ComplexOrder

/-- The weights `(p, 1 − p)`. -/
def pw (p : ℝ) (i : Fin 2) : ℝ := if i = 0 then p else 1 - p

/-- A link pair `diag(√p, √(1 − p))`. -/
def biasedLink (p : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  diagonal fun i => ((Real.sqrt (pw p i) : ℝ) : ℂ)

theorem pw_nonneg {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) (i : Fin 2) : 0 ≤ pw p i := by
  unfold pw; split_ifs <;> linarith

theorem biasedLink_mul {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) :
    biasedLink p * (biasedLink p)ᴴ = diagonal fun i => ((pw p i : ℝ) : ℂ) := by
  rw [biasedLink, diagonal_conjTranspose, diagonal_mul_diagonal]
  congr 1; funext i
  rw [Pi.star_apply, Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul,
    Real.mul_self_sqrt (pw_nonneg h0 h1 i)]

theorem biasedLink_pure {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) : IsPureState (biasedLink p) := by
  unfold IsPureState
  rw [biasedLink_mul h0 h1, trace_diagonal, Fin.sum_univ_two, ← Complex.ofReal_add,
    ← Complex.ofReal_one]
  congr 1
  norm_num [pw]

/-- **THEOREM**. The link `diag(√p, √(1 − p))` has entanglement the binary entropy of `p`. -/
theorem biasedLink_entropy {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) :
    linkEntropy (biasedLink p) = Real.binEntropy p := by
  have hD : (diagonal fun i => ((pw p i : ℝ) : ℂ)).IsHermitian := by
    rw [isHermitian_diagonal_iff]; intro _; exact Complex.conj_ofReal _
  rw [linkEntropy, specEntropy_congr _ hD (biasedLink_mul h0 h1), specEntropy_diagonal _ hD,
    Fin.sum_univ_two, Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub]
  simp [pw]

/-- `p_n = 1/(n + 2)`. -/
def bias (n : ℕ) : ℝ := 1 / ((n : ℝ) + 2)

theorem bias_pos (n : ℕ) : 0 < bias n := by unfold bias; positivity

theorem bias_lt_one (n : ℕ) : bias n < 1 := by
  unfold bias; rw [div_lt_one (by positivity)]; have := n.cast_nonneg (α := ℝ); linarith

/-- The entanglement per link of cut `n`, `E_n = H(p_n)`. -/
def linkE (n : ℕ) : ℝ := Real.binEntropy (bias n)

theorem linkE_pos (n : ℕ) : 0 < linkE n := Real.binEntropy_pos (bias_pos n) (bias_lt_one n)

theorem linkE_le_one (n : ℕ) : linkE n ≤ 1 :=
  Real.binEntropy_le_log_two.trans (Real.log_two_lt_d9.le.trans (by norm_num))

theorem linkE_tendsto : Tendsto linkE atTop (𝓝 0) := by
  have hb : Tendsto bias atTop (𝓝 0) := by
    unfold bias
    exact tendsto_const_nhds.div_atTop
      (tendsto_atTop_add_const_right _ 2 tendsto_natCast_atTop_atTop)
  have := (Real.binEntropy_continuous.tendsto 0).comp hb
  rwa [Real.binEntropy_zero] at this

/-- The reference link count `M_n = n ⌈1/E_n⌉`: `M_n E_n ≥ n`. -/
def refCount (n : ℕ) : ℕ := n * ⌈1 / linkE n⌉₊

theorem refCount_ge (n : ℕ) : (n : ℝ) ≤ refCount n * linkE n := by
  have hE := linkE_pos n
  have h := Nat.le_ceil (1 / linkE n)
  rw [refCount, Nat.cast_mul, mul_assoc]
  have : 1 ≤ (⌈1 / linkE n⌉₊ : ℝ) * linkE n := by
    rw [← div_le_iff₀ hE] at *; simpa using h
  nlinarith [n.cast_nonneg (α := ℝ)]

/-- The graph on `m` links with the first `j` links cut by the region `{true}`. -/
def stairGraph (m j : ℕ) : ExchangeGraph Bool (Fin m) := ⟨fun l b => if l.val < j then b else false⟩

theorem stair_card (m j : ℕ) : ((stairGraph m j).cutLinks {true}).card = min m j := by
  have : (stairGraph m j).cutLinks {true} = Finset.univ.filter fun l : Fin m => l.val < j := by
    ext l
    by_cases h : l.val < j <;> simp [ExchangeGraph.cutLinks, stairGraph, h]
  rw [this, Fin.card_filter_val_lt]

/-- The two-level matter: energies `(0, 1)`. -/
def matterE (c : Fin 2) : ℝ := c.val

/-- The matter state, at the boost unit `u = 1`, `ħ = 1`. -/
abbrev ρm : DensityMatrix (Fin 2) := gibbs matterE (2 * Real.pi * 1 / 1)

/-- Half the smaller weight of `ρm`. -/
def qm : ℝ := min (prob matterE (2 * Real.pi * 1 / 1) 0) (prob matterE (2 * Real.pi * 1 / 1) 1) / 2

theorem qm_pos : 0 < qm := by
  unfold qm; have := prob_pos matterE (2 * Real.pi * 1 / 1) 0
  have := prob_pos matterE (2 * Real.pi * 1 / 1) 1; positivity

/-- The perturbation moving weight `t` from level `0` to level `1`. -/
def δm (t : ℝ) : Matrix (Fin 2) (Fin 2) ℂ := diagonal fun c => ((if c = 0 then -t else t : ℝ) : ℂ)

/-- The clamped step. -/
def clampStep (s : ℝ) : ℝ := max (min s qm) (-qm)

theorem clampStep_abs (s : ℝ) : |clampStep s| ≤ qm := by
  unfold clampStep; rw [abs_le]; have := qm_pos
  constructor
  · exact le_max_right _ _
  · exact max_le (min_le_right _ _) (by linarith)

/-- `ρm` moved by `clampStep (ε t)`: a state for every `ε`, equal to `ρm + ε δm t` near `0`. -/
def famM (t ε : ℝ) : DensityMatrix (Fin 2) where
  mat := diagonal fun c =>
    ((prob matterE (2 * Real.pi * 1 / 1) c + (if c = 0 then -clampStep (ε * t) else clampStep (ε * t))
      : ℝ) : ℂ)
  posSemidef := by
    rw [posSemidef_diagonal_iff]
    intro c
    have hq : 2 * qm ≤ prob matterE (2 * Real.pi * 1 / 1) c := by
      unfold qm; fin_cases c
      · simp only [Fin.zero_eta]; linarith [min_le_left (prob matterE (2 * Real.pi * 1 / 1) 0)
          (prob matterE (2 * Real.pi * 1 / 1) 1)]
      · simp only [Fin.mk_one]; linarith [min_le_right (prob matterE (2 * Real.pi * 1 / 1) 0)
          (prob matterE (2 * Real.pi * 1 / 1) 1)]
    have ha := abs_le.mp (clampStep_abs (ε * t))
    have := qm_pos
    apply Complex.zero_le_real.mpr
    split_ifs <;> linarith [ha.1, ha.2]
  trace_eq_one := by
    rw [trace_diagonal, ← Complex.ofReal_sum, Fin.sum_univ_two, ← Complex.ofReal_one]
    have h := sum_prob matterE (2 * Real.pi * 1 / 1)
    rw [Fin.sum_univ_two] at h
    congr 1
    norm_num at h ⊢
    linarith

theorem famM_line (t : ℝ) :
    ∀ᶠ ε in 𝓝 (0 : ℝ), (famM t ε).mat = ρm.mat + (ε : ℂ) • δm t := by
  have hc : Tendsto (fun ε : ℝ => ε * t) (𝓝 0) (𝓝 0) := by
    simpa using (tendsto_id (x := 𝓝 (0 : ℝ))).mul_const t
  filter_upwards [hc.eventually (Ioo_mem_nhds (neg_lt_zero.mpr qm_pos) qm_pos)] with ε hε
  have hs : clampStep (ε * t) = ε * t := by
    unfold clampStep; rw [min_eq_left hε.2.le, max_eq_left hε.1.le]
  ext i j
  simp only [famM, hs, ρm, gibbs, δm, Matrix.add_apply, Matrix.smul_apply, diagonal_apply]
  by_cases h : i = j
  · subst h; fin_cases i <;> simp
  · simp [h]

theorem deltaK_δm (t : ℝ) :
    ((δm t * (gibbsBoost matterE one_pos 1).boost).trace).re = t := by
  simp [δm, gibbsBoost, ham, diagonal_mul_diagonal, trace_diagonal, Fin.sum_univ_two, matterE]

variable (d : ℕ) (T : Matrix (Fin d) (Fin d) ℝ)

/-- The link gain cut `n` gives frame `u`: the deficit formula's value rounded to a whole number
of links, clamped to the `M_n` links the reference leaves on either side. -/
def target (n : ℕ) (u : Fin d → ℝ) : ℤ :=
  max (-(refCount n : ℤ)) (min (refCount n : ℤ)
    (round (-(areaDeficitCoefficient d 1 * (u ⬝ᵥ (((2 * Real.pi) • T) *ᵥ u))) / linkE n)))

theorem target_bounds (n : ℕ) (u : Fin d → ℝ) :
    -(refCount n : ℤ) ≤ target d T n u ∧ target d T n u ≤ refCount n := by
  unfold target
  constructor
  · exact le_max_left _ _
  · exact max_le (by have := (refCount n).cast_nonneg (α := ℤ); omega) (min_le_left _ _)

/-- **Cut `n` of the folded whole that carries `T`.** `G = 2π T`, `ħ = 1`, `ℓ = 1`, `λ = X = 0`;
`2M_n` links of entanglement `E_n = H(1/(n + 2))` and area `a = E_n` (so `η = 1`, `G_N = 1/4`);
in frame `u` the region cuts `M_n + target n u` links against the reference's `M_n`; the matter is a
two-level `gibbsBoost` state moved in direction `δm (coef T(u,u))`. -/
def matterCut (hT : T.IsSymm) (n : ℕ) :
    ExchangeBall d Bool (Fin (2 * refCount n)) (Fin 2) (Fin 2) where
  einstein := (2 * Real.pi) • T
  stress := T
  einstein_symm := hT.smul _
  stress_symm := hT
  ħ := 1
  ħ_pos := one_pos
  ℓ := 1
  ℓ_pos := one_pos
  referenceCurvature := 0
  X := 0
  graph₀ := stairGraph _ (refCount n)
  graph := fun u => stairGraph _ ((refCount n : ℤ) + target d T n u).toNat
  ball₀ := {true}
  ball := fun _ => {true}
  ψ := fun _ => biasedLink (bias n)
  ψ_pure := fun _ => biasedLink_pure (bias_pos n).le (bias_lt_one n).le
  E := linkE n
  E_pos := linkE_pos n
  uniform := fun _ => biasedLink_entropy (bias_pos n).le (bias_lt_one n).le
  a := linkE n
  a_pos := linkE_pos n
  ρ := ρm
  faithful := gibbs_faithful _ _
  modular := gibbsBoost matterE one_pos 1
  modular_ħ := rfl
  δ := fun u => δm (areaDeficitCoefficient d 1 * (u ⬝ᵥ (T *ᵥ u)))
  fam := fun u ε => famM (areaDeficitCoefficient d 1 * (u ⬝ᵥ (T *ᵥ u))) ε
  line := fun _ => famM_line _

variable {d T}

theorem matterCut_linkGain (hT : T.IsSymm) (n : ℕ) (u : Fin d → ℝ) :
    (matterCut d T hT n).linkGain u = target d T n u := by
  obtain ⟨h1, h2⟩ := target_bounds d T n u
  simp only [ExchangeBall.linkGain, matterCut, stair_card]
  have hj : (((refCount n : ℤ) + target d T n u).toNat : ℤ) = refCount n + target d T n u :=
    Int.toNat_of_nonneg (by omega)
  have hle : ((refCount n : ℤ) + target d T n u).toNat ≤ 2 * refCount n := by omega
  rw [min_eq_right hle, min_eq_right (by omega : refCount n ≤ 2 * refCount n), hj]
  ring

theorem matterCut_energy (hT : T.IsSymm) (n : ℕ) : (matterCut d T hT n).BallModularEnergy := by
  intro u _
  simp only [ExchangeBall.deltaK, matterCut, deltaK_δm, add_zero]

theorem matterCut_η (hT : T.IsSymm) (n : ℕ) : (matterCut d T hT n).η = 1 :=
  div_self (linkE_pos n).ne'

theorem matterCut_defect (hT : T.IsSymm) (n : ℕ) {u : Fin d → ℝ} (hu : IsRestFrame u) :
    defect (matterCut d T hT n) u = misfit (matterCut d T hT n) u := by
  rw [defect_eq _ (matterCut_energy hT n) hu, matterCut_η, misfit]
  simp only [ExchangeBall.curvQuad, matterCut, coef, zero_smul, add_zero, smul_mulVec,
    dotProduct_smul, smul_eq_mul]
  ring

/-- **THEOREM**. In every frame, once `n ≥ coef |2π T(u,u)| + 1`, the cut's misfit is at most one
link's area `E_n`. -/
theorem matterCut_misfit_le (hd : 2 ≤ d) (hT : T.IsSymm) (u : Fin d → ℝ) :
    ∀ᶠ n in atTop, |misfit (matterCut d T hT n) u| ≤ linkE n := by
  set c := areaDeficitCoefficient d 1
  set Q := u ⬝ᵥ (((2 * Real.pi) • T) *ᵥ u)
  filter_upwards [eventually_ge_atTop ⌈c * |Q| + 1⌉₊] with n hn
  have hE := linkE_pos n
  have hE1 := linkE_le_one n
  have hn' : c * |Q| + 1 ≤ n := Nat.ceil_le.mp hn
  set x := -(c * Q) / linkE n
  have hr := abs_sub_round x
  have hM := refCount_ge n
  -- the clamp is inactive
  have hround : |(round x : ℝ)| ≤ refCount n := by
    have h1 : |(round x : ℝ)| ≤ |x| + 1 / 2 := by
      have := abs_sub_abs_le_abs_sub (round x : ℝ) x
      rw [abs_sub_comm] at hr; linarith
    have h2 : |x| = c * |Q| / linkE n := by
      rw [abs_div, abs_neg, abs_mul, abs_of_pos hE,
        abs_of_pos (areaDeficitCoefficient_pos hd one_pos)]
    have h3 : c * |Q| / linkE n + 1 ≤ refCount n := by
      rw [div_add_one hE.ne', div_le_iff₀ hE]; nlinarith
    linarith
  have ht : target d T n u = round x := by
    unfold target
    have := abs_le.mp hround
    have h1 : -(refCount n : ℤ) ≤ round x := by
      have : (-(refCount n : ℝ)) ≤ (round x : ℝ) := this.1
      exact_mod_cast this
    have h2 : round x ≤ (refCount n : ℤ) := by
      have : (round x : ℝ) ≤ (refCount n : ℝ) := this.2
      exact_mod_cast this
    rw [min_eq_right h2, max_eq_right h1]
  rw [misfit, ExchangeBall.deltaA, matterCut_linkGain, ht]
  have hq : (matterCut d T hT n).curvQuad u = Q := by
    simp only [ExchangeBall.curvQuad, matterCut, zero_smul, add_zero, Q]
  rw [hq]
  have e : (matterCut d T hT n).a * (round x : ℝ) + coef (matterCut d T hT n) * Q =
      linkE n * ((round x : ℝ) - x) := by
    simp only [matterCut, coef, x]; field_simp; ring
  rw [e, abs_mul, abs_of_pos hE, abs_sub_comm]
  nlinarith [abs_nonneg (x - round x)]

/-- **THEOREM-by-construction** (a folded whole with matter). For every symmetric `T`, a
`FoldedWhole` with stress `T` and `G = 2π T` (`ħ = η = 1`, so `8πG_N = 2π`, `Λ = 0`). Its cuts are
`matterCut`: finitely many links each, every link's entanglement `E_n → 0` at fixed area per
entanglement, and `M_n E_n ≥ n` links on either side of the reference; the matter sector is one
two-level system with first-order perturbation directions. -/
def matterWhole (hd : 2 ≤ d) (hT : T.IsSymm) :
    FoldedWhole d (fun _ => Bool) (fun n => Fin (2 * refCount n)) (fun _ => Fin 2)
      (fun _ => Fin 2) where
  cut := matterCut d T hT
  G := (2 * Real.pi) • T
  T := T
  ħ := 1
  η := 1
  G_eq := fun _ => rfl
  T_eq := fun _ => rfl
  ħ_eq := fun _ => rfl
  η_eq := fun n => matterCut_η hT n
  counted := fun u _ => by
    have hc := areaDeficitCoefficient_pos hd (one_pos (α := ℝ))
    have hlim : Tendsto (fun n => linkE n / areaDeficitCoefficient d 1) atTop (𝓝 0) := by
      simpa using linkE_tendsto.div_const (areaDeficitCoefficient d 1)
    refine squeeze_zero_norm' ?_ hlim
    filter_upwards [matterCut_misfit_le hd hT u] with n hn
    rw [Real.norm_eq_abs, abs_div, abs_of_pos (show 0 < coef (matterCut d T hT n) from hc)]
    exact div_le_div_of_nonneg_right hn hc.le
  locks := fun u hu => by
    have hc := areaDeficitCoefficient_pos hd (one_pos (α := ℝ))
    have hlim : Tendsto (fun n => linkE n / areaDeficitCoefficient d 1) atTop (𝓝 0) := by
      simpa using linkE_tendsto.div_const (areaDeficitCoefficient d 1)
    refine squeeze_zero_norm' ?_ hlim
    filter_upwards [matterCut_misfit_le hd hT u] with n hn
    rw [matterCut_defect hT n hu, Real.norm_eq_abs, abs_div,
      abs_of_pos (show 0 < coef (matterCut d T hT n) from hc)]
    exact div_le_div_of_nonneg_right hn hc.le
  energy := matterCut_energy hT

/-- Dust at rest: energy density `1`, no stress. -/
def dust (d : ℕ) : Matrix (Fin d) (Fin d) ℝ := diagonal fun i => if i.val = 0 then 1 else 0

theorem dust_symm (d : ℕ) : (dust d).IsSymm := by
  rw [dust, Matrix.IsSymm, diagonal_transpose]

/-- **THEOREM**. Dust is not a multiple of the metric. -/
theorem dust_not_vacuum (hd : 2 ≤ d) : ¬ ∃ c : ℝ, dust d = c • minkowskiMatrix d := by
  rintro ⟨c, hc⟩
  have h0 := congrFun (congrFun hc ⟨0, by omega⟩) ⟨0, by omega⟩
  have h1 := congrFun (congrFun hc ⟨1, by omega⟩) ⟨1, by omega⟩
  simp [dust, minkowskiMatrix] at h0 h1
  linarith

/-- **THEOREM** (the commitment is consistent with matter). A folded whole whose stress is not a
multiple of the metric: dust. By §4 none of its cuts satisfies `Equilibrium` with
`ExactLinkDeficit`, or `LinkDeficit τ` for any `τ`. -/
theorem exists_matter_whole (hd : 2 ≤ d) :
    ∃ W : FoldedWhole d (fun _ => Bool) (fun n => Fin (2 * refCount n)) (fun _ => Fin 2)
      (fun _ => Fin 2), ¬ ∃ c : ℝ, W.T = c • minkowskiMatrix d :=
  ⟨matterWhole hd (dust_symm d), dust_not_vacuum hd⟩

end Matter

end

end Unification.RegistrationCore.FoldCommitment

#print axioms Unification.RegistrationCore.FoldCommitment.coupling_pos
#print axioms Unification.RegistrationCore.FoldCommitment.coupling_mul_η
#print axioms Unification.RegistrationCore.FoldCommitment.defect_eq
#print axioms Unification.RegistrationCore.FoldCommitment.frame_identity
#print axioms Unification.RegistrationCore.FoldCommitment.einstein_with_defects
#print axioms Unification.RegistrationCore.FoldCommitment.linkGain_abs_le
#print axioms Unification.RegistrationCore.FoldCommitment.deltaA_abs_le
#print axioms Unification.RegistrationCore.FoldCommitment.deltaS_area_abs_le
#print axioms Unification.RegistrationCore.FoldCommitment.misfit_ge
#print axioms Unification.RegistrationCore.FoldCommitment.defect_ge
#print axioms Unification.RegistrationCore.FoldCommitment.curvature_vacuum_of_linkDeficit
#print axioms Unification.RegistrationCore.FoldCommitment.unbounded_of_not_smul
#print axioms Unification.RegistrationCore.FoldCommitment.FoldedWhole.lam_tendsto
#print axioms Unification.RegistrationCore.FoldCommitment.FoldedWhole.einstein
#print axioms Unification.RegistrationCore.FoldCommitment.FoldedWhole.locks_of_shared_ℓ
#print axioms Unification.RegistrationCore.FoldCommitment.FoldedWhole.finite_cut_short
#print axioms Unification.RegistrationCore.FoldCommitment.FoldedWhole.stress_vacuum_of_curvature
#print axioms Unification.RegistrationCore.FoldCommitment.FoldedWhole.no_cut_counted
#print axioms Unification.RegistrationCore.FoldCommitment.FoldedWhole.cut_defect_unbounded
#print axioms Unification.RegistrationCore.FoldCommitment.FoldedWhole.cut_misfit_unbounded
#print axioms Unification.RegistrationCore.FoldCommitment.FoldedWhole.capacity_tendsto
#print axioms Unification.RegistrationCore.FoldCommitment.flatWhole
#print axioms Unification.RegistrationCore.FoldCommitment.flatWhole_vacuum
#print axioms Unification.RegistrationCore.FoldCommitment.biasedLink_entropy
#print axioms Unification.RegistrationCore.FoldCommitment.famM_line
#print axioms Unification.RegistrationCore.FoldCommitment.matterCut_linkGain
#print axioms Unification.RegistrationCore.FoldCommitment.matterCut_defect
#print axioms Unification.RegistrationCore.FoldCommitment.matterCut_misfit_le
#print axioms Unification.RegistrationCore.FoldCommitment.matterWhole
#print axioms Unification.RegistrationCore.FoldCommitment.dust_not_vacuum
#print axioms Unification.RegistrationCore.FoldCommitment.exists_matter_whole
