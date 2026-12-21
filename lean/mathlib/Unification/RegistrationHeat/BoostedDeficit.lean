import Unification.RegistrationHeat.LinkHamiltonian
import Unification.Geometry.GaussPoint
import Unification.Geometry.NormalJet

/-!
# The link deficit in every rest frame (section AN, steps 3–5)

Section AN of `docs/REGISTRATION_HEAT.md`. Section AE proved the fixed-volume area deficit for
slices of constant curvature, which reaches every rest frame only at a maximally symmetric centre;
section AK showed what goes wrong if a boosted frame's ball is counted against the round slice
(`esu_boosted_counts`). Here each rest frame's ball is counted against **its own slice**: the slice
through `p` orthogonal to `u` with vanishing second fundamental form at `p`, whose scalar curvature
at `p` is `R_u = 2 G(u, u)` (`GaussPoint.gauss_scalar`), and whose small sphere at fixed volume has
area `4πℓ² − (4πℓ⁴/15)(R_u/2)` to second order, with only `R_u` entering
(`NormalJet.only_scalar`, `NormalJet.jet_deficit`).

**Named hypotheses.**
* `SliceCountedIn B R τ u`: the links crossing the boundary of the ball in frame `u`, times the area
  per link, are within `τ` of the second-order area of the coordinate sphere, of radius at most `2ℓ`,
  whose second-order ball has the flat volume, in a slice of scalar curvature `R` at its centre.
* `SecondOrderCounted B P τ`: in every rest frame, the link area is within `τ` of the slice's
  second-order fixed-volume area `4πℓ² − (4πℓ⁴/15)(R_u/2)` itself (its `ℓ⁴` truncation).

**THEOREMS.**
* `slice_deficit_in_frame`: `|δA(u) + coef (R/2 − 3K')| ≤ tol(R/6, K', τ, ℓ)` from
  `SliceCountedIn` and AE's `ReferenceCounted`.
* `frame_equation_sliced`: in every rest frame `u` whose slice lies in the small-ball window
  (`16 |R_u/6| ℓ² ≤ 1`), with `BallModularEnergy` and stationarity in that frame:
  `|G(u, u) − 3K' − α (T(u, u) + X)| ≤ tol(R_u/6, K', τ, ℓ)/coef`. The frame's tolerance grows with
  `R_u` and so with the boost.
* `slice_window_bounded_iff`: the slices' scalar curvatures are bounded over all rest frames exactly
  when `G ∝ η`. With matter (any `G` not a multiple of the metric) no fixed `ℓ` puts every rest
  frame's slice in the window.
* `entries_of_probes`, `einstein_within_window`: from ten rest frames with `u⁰ ≤ 3` (`probes`), all
  in the window: **every entry of `G_ab + (3K' + αX) η_ab − α T_ab` is at most `8 tol(κ, K', τ, ℓ)/coef`
  in size**: Einstein's equation, the whole tensor, with matter, from link counts, to within the
  link granularity and the curvature remainder.
* `secondOrder_of_sliceCounted`, `linkDeficit_of_secondOrder`, `einstein_every_slice`: the exact
  route. `SecondOrderCounted` gives `LinkDeficit (2τ + (6π/5)K'²ℓ⁶)` and, through section Z's
  `einstein_within_links`, `G_ab + Λ η_ab = 8πG T_ab` exactly with
  `|Λ − (3K' + αX)| ≤ (2τ + (6π/5)K'²ℓ⁶)/coef`.
* The Einstein static universe: `esu_point_einstein` (the static round slice's point curvature has
  the library's Einstein tensor), `esu_slice` (`R_u = 6/a² + (4/a²) Σᵢ uᵢ²`), `esu_sliced_frame` (every
  rest frame's sliced equation reads `|1/a² − (3K' + αX)| ≤ tol/coef`: no constraint on the boost,
  where AK's round-slice count forced `(2/a²) Σᵢ uᵢ² ≤ 2 tol/coef`), `esu_every_slice` (the exact
  route fixes `αρ₀ = 2/a²` and `Λ = 1/a²` from the links alone), `esu_window_iff`.
-/

namespace Unification.RegistrationCore.BoostedDeficit

open Matrix
open Unification.Geometry
open Unification.Geometry.GaussPoint
open Unification.Geometry.NormalJet (polyVolume polyArea poly_deficit_bound polyArea_zero
  polyVolume_zero)
open Unification.Geometry.SmallBall
open Unification.Geometry.StaticConformal
open Unification.Geometry.StaticWitness
open Unification.Geometry.ConformalFRW (δ δ_self δ_ne)
open Unification.Jacobson (minkowskiMatrix minkowskiForm basisVec)
open Unification.EntanglementEquilibrium
open Unification.RegistrationCore.CutEquilibrium
open Unification.RegistrationCore.LinkHamiltonian

noncomputable section

variable {Vx L S ι : Type*} [DecidableEq Vx] [Fintype L] [DecidableEq L] [Fintype S]
  [DecidableEq S] [Fintype ι] [DecidableEq ι]

/-! ## Step 3: the deficit of each frame's own slice -/

/-- **NAMED HYPOTHESIS** (the link count of the sphere of frame `u`'s slice). The links crossing the
boundary of the ball in frame `u`, times `a`, are within `τ` of `polyArea (R/6) r`: the second-order
area (`NormalJet.jetArea_eq`) of the coordinate sphere of radius `r ≤ 2ℓ` whose second-order ball
has the flat volume (`NormalJet.jetVolume_eq`), in a slice of scalar curvature `R` at the centre.
By `NormalJet.only_scalar` this is the same for every slice with that scalar curvature. -/
def SliceCountedIn (B : ExchangeBall 4 Vx L S ι) (R τ : ℝ) (u : Fin 4 → ℝ) : Prop :=
  ∃ r, 0 ≤ r ∧ r ≤ 2 * B.ℓ ∧ polyVolume (R / 6) r = polyVolume 0 B.ℓ ∧
    |(B.graph u).area (B.ball u) B.a - polyArea (R / 6) r| ≤ τ

/-- **THEOREM** (the deficit in one frame, from its own slice). If the links count the sphere of a
slice of scalar curvature `R` in frame `u` and the reference's those of the slice `K'`, with
`16|R/6|ℓ², 16|K'|ℓ² ≤ 1`: `|δA(u) + coef · (R/2 − 3K')| ≤ tol(R/6, K', τ, ℓ)`. -/
theorem slice_deficit_in_frame (B : ExchangeBall 4 Vx L S ι) {R K' τ : ℝ}
    (hK : 16 * |R / 6| * B.ℓ ^ 2 ≤ 1) (hK' : 16 * |K'| * B.ℓ ^ 2 ≤ 1) {u : Fin 4 → ℝ}
    (hu : SliceCountedIn B R τ u) (h0 : B.ReferenceCounted K' τ) :
    |B.deltaA u + areaDeficitCoefficient 4 B.ℓ * (R / 2 - 3 * K')| ≤
      ExchangeBall.tol (R / 6) K' τ B.ℓ := by
  obtain ⟨r, hr, hr2, hV, hA⟩ := hu
  obtain ⟨r', hr', hV', hA'⟩ := h0
  have g1 := poly_deficit_bound B.ℓ_pos hK hr hr2 hV
  have g2 := area_deficit_bound B.ℓ_pos hK' hr' hV'
  rw [polyArea_zero] at g1
  rw [sphereArea_zero] at g2
  rw [B.deltaA_eq_area, ExchangeBall.tol]
  have e : (B.graph u).area (B.ball u) B.a - B.graph₀.area B.ball₀ B.a +
      areaDeficitCoefficient 4 B.ℓ * (R / 2 - 3 * K') =
      ((B.graph u).area (B.ball u) B.a - polyArea (R / 6) r) -
        (B.graph₀.area B.ball₀ B.a - sphereArea K' r') +
      (((polyArea (R / 6) r - 4 * Real.pi * B.ℓ ^ 2) +
          areaDeficitCoefficient 4 B.ℓ * (3 * (R / 6))) -
        ((sphereArea K' r' - 4 * Real.pi * B.ℓ ^ 2) + areaDeficitCoefficient 4 B.ℓ * (3 * K'))) := by
    ring
  rw [e]
  calc _ ≤ |((B.graph u).area (B.ball u) B.a - polyArea (R / 6) r) -
          (B.graph₀.area B.ball₀ B.a - sphereArea K' r')| +
        |((polyArea (R / 6) r - 4 * Real.pi * B.ℓ ^ 2) +
          areaDeficitCoefficient 4 B.ℓ * (3 * (R / 6))) -
        ((sphereArea K' r' - 4 * Real.pi * B.ℓ ^ 2) + areaDeficitCoefficient 4 B.ℓ * (3 * K'))| :=
        abs_add_le _ _
    _ ≤ (τ + τ) + (6 * Real.pi / 5 * ((R / 6) ^ 2 * B.ℓ ^ 6) +
          6 * Real.pi / 5 * (K' ^ 2 * B.ℓ ^ 6)) := by
        gcongr
        · exact (abs_sub _ _).trans (add_le_add hA hA')
        · exact (abs_sub _ _).trans (add_le_add g1 g2)
    _ = _ := by ring

/-- `G(u, u) − λ` for a rest frame, with `λ = 3K'`. -/
theorem curvQuad_rest (B : ExchangeBall 4 Vx L S ι) {K' : ℝ}
    (hlam : B.referenceCurvature = 3 * K') {u : Fin 4 → ℝ} (hu : IsRestFrame u) :
    B.curvQuad u = u ⬝ᵥ (B.einstein *ᵥ u) - 3 * K' := by
  have h1 : minkowskiForm u u = -1 := hu.1
  rw [minkowskiForm] at h1
  rw [ExchangeBall.curvQuad, Matrix.add_mulVec, dotProduct_add, Matrix.smul_mulVec,
    dotProduct_smul, h1, hlam, smul_eq_mul]
  ring

/-- **THEOREM** (the frame equation from the frame's own slice). At a point whose curvature is
`P` (`B.einstein = P.einstein`), with `λ = 3K'`: in any rest frame `u` whose slice
(`R_u = sliceScalar P u`) is in the window `16|R_u/6|ℓ² ≤ 1`, if the links count that slice's
sphere and the reference's those of `K'`, and `BallModularEnergy` and stationarity hold in that
frame, then `|G(u, u) − 3K' − α (T(u, u) + X)| ≤ tol(R_u/6, K', τ, ℓ)/(4πℓ⁴/15)`. -/
theorem frame_equation_sliced (B : ExchangeBall 4 Vx L S ι) (P : PointCurvature 4)
    (hG : B.einstein = P.einstein) {K' τ : ℝ} (hlam : B.referenceCurvature = 3 * K')
    {u : Fin 4 → ℝ} (hu : IsRestFrame u) (hK : 16 * |sliceScalar P u / 6| * B.ℓ ^ 2 ≤ 1)
    (hK' : 16 * |K'| * B.ℓ ^ 2 ≤ 1) (hc : SliceCountedIn B (sliceScalar P u) τ u)
    (h0 : B.ReferenceCounted K' τ)
    (hM : B.deltaK u = areaDeficitCoefficient 4 B.ℓ * (u ⬝ᵥ (B.stress *ᵥ u) + B.X))
    (hEq : B.deltaS_area u + B.deltaS_matter u = 0) :
    |u ⬝ᵥ (B.einstein *ᵥ u) - 3 * K' - α B * (u ⬝ᵥ (B.stress *ᵥ u) + B.X)| ≤
      ExchangeBall.tol (sliceScalar P u / 6) K' τ B.ℓ / (4 * Real.pi * B.ℓ ^ 4 / 15) := by
  have hD := slice_deficit_in_frame B hK hK' hc h0
  have hgs : sliceScalar P u / 2 - 3 * K' = B.curvQuad u := by
    rw [curvQuad_rest B hlam hu, hG, gauss_scalar P hu.1]; ring
  rw [hgs] at hD
  have := B.frame_equation hD hM hEq
  rw [curvQuad_rest B hlam hu, areaDeficitCoefficient_four] at this
  exact this

/-- **THEOREM** (the window, exactly). The scalar curvatures of the slices of all rest frames at a
point are bounded exactly when the Einstein tensor there is a multiple of the metric (vacuum
energy only). So with matter no fixed `ℓ` puts every rest frame's slice in the window
`16|R_u/6|ℓ² ≤ 1`, and AE's remainder `(6π/5)(R_u/6)²ℓ⁶` is unbounded over the frames. -/
theorem slice_window_bounded_iff (P : PointCurvature 4) (hs : P.einstein.IsSymm) :
    (∃ κ, ∀ u, IsRestFrame u → |sliceScalar P u| ≤ κ) ↔
      ∃ c : ℝ, P.einstein = c • minkowskiMatrix 4 := by
  constructor
  · rintro ⟨κ, hκ⟩
    refine ⟨_, symm_eq_smul_of_restFrame_bounded (by norm_num) _ hs (κ / 2) fun u hu => ?_⟩
    have h := hκ u hu
    rw [gauss_scalar P hu.1, abs_mul, abs_two] at h
    linarith
  · rintro ⟨c, hc⟩
    refine ⟨2 * |c|, fun u hu => ?_⟩
    have h1 : minkowskiForm u u = -1 := hu.1
    rw [minkowskiForm] at h1
    rw [gauss_scalar P hu.1, hc, Matrix.smul_mulVec, dotProduct_smul, h1, smul_eq_mul, abs_mul,
      abs_two]
    simp

/-! ## The whole tensor from ten rest frames in the window -/

/-- Ten rest frames, all with `u⁰ ≤ 3`: `e₀`, `(5/4) e₀ ± (3/4) eᵢ`, `3 e₀ + 2 eᵢ + 2 eⱼ`. -/
def probes : List (Fin 4 → ℝ) :=
  [![1, 0, 0, 0], ![5 / 4, 3 / 4, 0, 0], ![5 / 4, -(3 / 4), 0, 0], ![5 / 4, 0, 3 / 4, 0],
    ![5 / 4, 0, -(3 / 4), 0], ![5 / 4, 0, 0, 3 / 4], ![5 / 4, 0, 0, -(3 / 4)], ![3, 2, 2, 0],
    ![3, 2, 0, 2], ![3, 0, 2, 2]]

/-- **THEOREM**. Every probe is a rest frame. -/
theorem probes_rest : ∀ u ∈ probes, IsRestFrame u := by
  intro u hu
  simp only [probes, List.mem_cons, List.not_mem_nil, or_false] at hu
  rcases hu with h | h | h | h | h | h | h | h | h | h <;> subst h <;>
    refine ⟨?_, ?_⟩ <;>
    simp [IsUnitTimelike, minkowskiForm, minkowskiMatrix, timeCoord, dotProduct, mulVec,
      Fin.sum_univ_four, Matrix.diagonal_apply] <;> norm_num

/-- One boost direction: `M₀ᵢ` and `Mᵢᵢ` from `M₀₀` and the two probes `(5/4) e₀ ± (3/4) eᵢ`. -/
theorem pair_bounds {m00 m0i mii ε : ℝ} (h0 : |m00| ≤ ε)
    (hp : |25 / 16 * m00 + 15 / 8 * m0i + 9 / 16 * mii| ≤ ε)
    (hm : |25 / 16 * m00 - 15 / 8 * m0i + 9 / 16 * mii| ≤ ε) :
    |m0i| ≤ 8 / 15 * ε ∧ |mii| ≤ 41 / 9 * ε := by
  rw [abs_le] at h0 hp hm
  exact ⟨abs_le.2 ⟨by linarith, by linarith⟩, abs_le.2 ⟨by linarith, by linarith⟩⟩

/-- Two directions: `Mᵢⱼ` from the probe `3 e₀ + 2 eᵢ + 2 eⱼ`. -/
theorem two_bound {m00 m0i m0j mii mjj mij ε : ℝ} (h0 : |m00| ≤ ε) (hi : |m0i| ≤ 8 / 15 * ε)
    (hj : |m0j| ≤ 8 / 15 * ε) (hii : |mii| ≤ 41 / 9 * ε) (hjj : |mjj| ≤ 41 / 9 * ε)
    (hq : |9 * m00 + 12 * m0i + 12 * m0j + 4 * mii + 4 * mjj + 8 * mij| ≤ ε) :
    |mij| ≤ 8 * ε := by
  rw [abs_le] at h0 hi hj hii hjj hq
  exact abs_le.2 ⟨by linarith, by linarith⟩

/-- **THEOREM** (a symmetric form from its values on the ten probes). If `|uᵀ M u| ≤ ε` on every
probe, every entry of the symmetric `M` is at most `8ε` in size. -/
theorem entries_of_probes (M : Matrix (Fin 4) (Fin 4) ℝ) (hM : M.IsSymm) {ε : ℝ}
    (h : ∀ u ∈ probes, |u ⬝ᵥ (M *ᵥ u)| ≤ ε) : ∀ a b, |M a b| ≤ 8 * ε := by
  have hs : ∀ a b, M b a = M a b := fun a b => hM.apply a b
  have ev : ∀ u : Fin 4 → ℝ, u ⬝ᵥ (M *ᵥ u) = ∑ a, ∑ b, u a * M a b * u b := by
    intro u; simp only [dotProduct, mulVec, Finset.mul_sum]
    exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
  have g : ∀ u ∈ probes, |∑ a, ∑ b, u a * M a b * u b| ≤ ε := fun u hu => (ev u) ▸ h u hu
  have p0 := g ![1, 0, 0, 0] (by simp [probes])
  have p1 := g ![5 / 4, 3 / 4, 0, 0] (by simp [probes])
  have p2 := g ![5 / 4, -(3 / 4), 0, 0] (by simp [probes])
  have p3 := g ![5 / 4, 0, 3 / 4, 0] (by simp [probes])
  have p4 := g ![5 / 4, 0, -(3 / 4), 0] (by simp [probes])
  have p5 := g ![5 / 4, 0, 0, 3 / 4] (by simp [probes])
  have p6 := g ![5 / 4, 0, 0, -(3 / 4)] (by simp [probes])
  have p7 := g ![3, 2, 2, 0] (by simp [probes])
  have p8 := g ![3, 2, 0, 2] (by simp [probes])
  have p9 := g ![3, 0, 2, 2] (by simp [probes])
  simp only [Fin.sum_univ_four, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons, zero_mul, mul_zero, add_zero,
    one_mul, mul_one] at p0 p1 p2 p3 p4 p5 p6 p7 p8 p9
  rw [hs 1 0] at p1 p2 p7 p8
  rw [hs 2 0] at p3 p4 p7 p9
  rw [hs 3 0] at p5 p6 p8 p9
  rw [hs 2 1] at p7
  rw [hs 3 1] at p8
  rw [hs 3 2] at p9
  have q1 := pair_bounds (m0i := M 1 0) (mii := M 1 1) p0 (by convert p1 using 2; ring)
    (by convert p2 using 2; ring)
  have q2 := pair_bounds (m0i := M 2 0) (mii := M 2 2) p0 (by convert p3 using 2; ring)
    (by convert p4 using 2; ring)
  have q3 := pair_bounds (m0i := M 3 0) (mii := M 3 3) p0 (by convert p5 using 2; ring)
    (by convert p6 using 2; ring)
  have r12 := two_bound (mij := M 2 1) p0 q1.1 q2.1 q1.2 q2.2 (by convert p7 using 2; ring)
  have r13 := two_bound (mij := M 3 1) p0 q1.1 q3.1 q1.2 q3.2 (by convert p8 using 2; ring)
  have r23 := two_bound (mij := M 3 2) p0 q2.1 q3.1 q2.2 q3.2 (by convert p9 using 2; ring)
  have hε : 0 ≤ ε := le_trans (abs_nonneg _) p0
  have w : ∀ {x c : ℝ}, |x| ≤ c * ε → c ≤ 8 → |x| ≤ 8 * ε := fun hx hc =>
    hx.trans (mul_le_mul_of_nonneg_right hc hε)
  intro a b
  fin_cases a <;> fin_cases b <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue]
  · exact w (c := 1) (by simpa using p0) (by norm_num)
  · rw [hs]; exact w q1.1 (by norm_num)
  · rw [hs]; exact w q2.1 (by norm_num)
  · rw [hs]; exact w q3.1 (by norm_num)
  · exact w q1.1 (by norm_num)
  · exact w q1.2 (by norm_num)
  · rw [hs]; exact r12
  · rw [hs]; exact r13
  · exact w q2.1 (by norm_num)
  · exact r12
  · exact w q2.2 (by norm_num)
  · rw [hs]; exact r23
  · exact w q3.1 (by norm_num)
  · exact r13
  · exact r23
  · exact w q3.2 (by norm_num)

/-- **THEOREM** (Einstein's equation, the whole tensor with matter, from link counts in ten rest
frames in the window). At a point with curvature `P` (`B.einstein = P.einstein`), `λ = 3K'`, and
`κ ≥ 0` with `16κℓ² ≤ 1`, `16|K'|ℓ² ≤ 1`: if in each of the ten `probes` the slice's
`|R_u/6| ≤ κ`, the links count that slice's sphere (`SliceCountedIn`), and `BallModularEnergy` and
stationarity hold, and the reference's links count the slice `K'`, then every entry of
`G_ab + (3K' + αX) η_ab − α T_ab` is at most `8 tol(κ, K', τ, ℓ)/(4πℓ⁴/15)` in size. -/
theorem einstein_within_window (B : ExchangeBall 4 Vx L S ι) (P : PointCurvature 4)
    (hG : B.einstein = P.einstein) {K' τ κ : ℝ} (hlam : B.referenceCurvature = 3 * K')
    (hκ : 16 * κ * B.ℓ ^ 2 ≤ 1) (hK' : 16 * |K'| * B.ℓ ^ 2 ≤ 1)
    (hR : ∀ u ∈ probes, |sliceScalar P u / 6| ≤ κ)
    (hc : ∀ u ∈ probes, SliceCountedIn B (sliceScalar P u) τ u) (h0 : B.ReferenceCounted K' τ)
    (hM : ∀ u ∈ probes, B.deltaK u = areaDeficitCoefficient 4 B.ℓ * (u ⬝ᵥ (B.stress *ᵥ u) + B.X))
    (hEq : ∀ u ∈ probes, B.deltaS_area u + B.deltaS_matter u = 0) :
    ∀ a b, |(B.einstein + (3 * K' + α B * B.X) • minkowskiMatrix 4 - α B • B.stress) a b| ≤
      8 * (ExchangeBall.tol κ K' τ B.ℓ / (4 * Real.pi * B.ℓ ^ 4 / 15)) := by
  have hcoef : 0 < 4 * Real.pi * B.ℓ ^ 4 / 15 := by have := B.ℓ_pos; positivity
  apply entries_of_probes
  · rw [Matrix.IsSymm, Matrix.transpose_sub, Matrix.transpose_add, Matrix.transpose_smul,
      Matrix.transpose_smul, B.einstein_symm.eq, B.stress_symm.eq,
      (Unification.Jacobson.minkowskiMatrix_isSymm 4).eq]
  intro u hu
  have hr := probes_rest u hu
  have hwin : 16 * |sliceScalar P u / 6| * B.ℓ ^ 2 ≤ 1 := by
    have := hR u hu
    have : 16 * |sliceScalar P u / 6| * B.ℓ ^ 2 ≤ 16 * κ * B.ℓ ^ 2 := by gcongr
    linarith
  have hf := frame_equation_sliced B P hG hlam hr hwin hK' (hc u hu) h0 (hM u hu) (hEq u hu)
  have h1 : minkowskiForm u u = -1 := hr.1
  rw [minkowskiForm] at h1
  have e : u ⬝ᵥ ((B.einstein + (3 * K' + α B * B.X) • minkowskiMatrix 4 - α B • B.stress) *ᵥ u) =
      u ⬝ᵥ (B.einstein *ᵥ u) - 3 * K' - α B * (u ⬝ᵥ (B.stress *ᵥ u) + B.X) := by
    rw [Matrix.sub_mulVec, Matrix.add_mulVec, dotProduct_sub, dotProduct_add, Matrix.smul_mulVec,
      Matrix.smul_mulVec, dotProduct_smul, dotProduct_smul, h1, smul_eq_mul, smul_eq_mul]
    ring
  rw [e]
  refine hf.trans ?_
  apply div_le_div_of_nonneg_right _ hcoef.le
  simp only [ExchangeBall.tol]
  have : (sliceScalar P u / 6) ^ 2 ≤ κ ^ 2 := by
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hR u hu) 2
  gcongr

/-! ## The exact route: the slices' second-order term in every rest frame -/

/-- **NAMED HYPOTHESIS** (the exact route). In every rest frame the link area is within `τ` of the
second-order fixed-volume area of that frame's slice, `4πℓ² − (4πℓ⁴/15)(R_u/2)`,
`R_u = sliceScalar P u`. -/
def SecondOrderCounted (B : ExchangeBall 4 Vx L S ι) (P : PointCurvature 4) (τ : ℝ) : Prop :=
  ∀ u, IsRestFrame u → |(B.graph u).area (B.ball u) B.a -
    (4 * Real.pi * B.ℓ ^ 2 - areaDeficitCoefficient 4 B.ℓ * (sliceScalar P u / 2))| ≤ τ

/-- **THEOREM** (the two link statements differ by the geometric remainder). In a frame in the
window, `SliceCountedIn` with `τ` gives the second-order statement with
`τ + (6π/5)(R_u/6)²ℓ⁶`. -/
theorem secondOrder_of_sliceCounted (B : ExchangeBall 4 Vx L S ι) {R τ : ℝ}
    (hK : 16 * |R / 6| * B.ℓ ^ 2 ≤ 1) {u : Fin 4 → ℝ} (hc : SliceCountedIn B R τ u) :
    |(B.graph u).area (B.ball u) B.a - (4 * Real.pi * B.ℓ ^ 2 -
        areaDeficitCoefficient 4 B.ℓ * (R / 2))| ≤
      τ + 6 * Real.pi / 5 * ((R / 6) ^ 2 * B.ℓ ^ 6) := by
  obtain ⟨r, hr, hr2, hV, hA⟩ := hc
  have g := poly_deficit_bound B.ℓ_pos hK hr hr2 hV
  rw [polyArea_zero] at g
  have e : (B.graph u).area (B.ball u) B.a - (4 * Real.pi * B.ℓ ^ 2 -
      areaDeficitCoefficient 4 B.ℓ * (R / 2)) =
      ((B.graph u).area (B.ball u) B.a - polyArea (R / 6) r) +
      ((polyArea (R / 6) r - 4 * Real.pi * B.ℓ ^ 2) +
        areaDeficitCoefficient 4 B.ℓ * (3 * (R / 6))) := by ring
  rw [e]
  exact (abs_add_le _ _).trans (add_le_add hA g)

/-- **THEOREM** (`LinkDeficit` in every rest frame). At a point with curvature `P`, `λ = 3K'`,
`16|K'|ℓ² ≤ 1`: `SecondOrderCounted P τ` and `ReferenceCounted K' τ` give
`LinkDeficit (2τ + (6π/5)K'²ℓ⁶)`. -/
theorem linkDeficit_of_secondOrder (B : ExchangeBall 4 Vx L S ι) (P : PointCurvature 4)
    (hG : B.einstein = P.einstein) {K' τ : ℝ} (hlam : B.referenceCurvature = 3 * K')
    (hK' : 16 * |K'| * B.ℓ ^ 2 ≤ 1) (hS : SecondOrderCounted B P τ)
    (h0 : B.ReferenceCounted K' τ) :
    B.LinkDeficit (2 * τ + 6 * Real.pi / 5 * (K' ^ 2 * B.ℓ ^ 6)) := by
  intro u hu
  obtain ⟨r', hr', hV', hA'⟩ := h0
  have g2 := area_deficit_bound B.ℓ_pos hK' hr' hV'
  rw [sphereArea_zero] at g2
  have hA := hS u hu
  have hq : B.curvQuad u = sliceScalar P u / 2 - 3 * K' := by
    rw [curvQuad_rest B hlam hu, hG, gauss_scalar P hu.1]; ring
  rw [hq, B.deltaA_eq_area]
  have e : (B.graph u).area (B.ball u) B.a - B.graph₀.area B.ball₀ B.a +
      areaDeficitCoefficient 4 B.ℓ * (sliceScalar P u / 2 - 3 * K') =
      ((B.graph u).area (B.ball u) B.a - (4 * Real.pi * B.ℓ ^ 2 -
        areaDeficitCoefficient 4 B.ℓ * (sliceScalar P u / 2))) -
      (B.graph₀.area B.ball₀ B.a - sphereArea K' r') -
      ((sphereArea K' r' - 4 * Real.pi * B.ℓ ^ 2) + areaDeficitCoefficient 4 B.ℓ * (3 * K')) := by
    ring
  rw [e]
  calc _ ≤ |((B.graph u).area (B.ball u) B.a - (4 * Real.pi * B.ℓ ^ 2 -
          areaDeficitCoefficient 4 B.ℓ * (sliceScalar P u / 2))) -
        (B.graph₀.area B.ball₀ B.a - sphereArea K' r')| +
        |(sphereArea K' r' - 4 * Real.pi * B.ℓ ^ 2) + areaDeficitCoefficient 4 B.ℓ * (3 * K')| :=
        abs_sub _ _
    _ ≤ (τ + τ) + 6 * Real.pi / 5 * (K' ^ 2 * B.ℓ ^ 6) := by
        gcongr
        exact (abs_sub _ _).trans (add_le_add hA hA')
    _ = _ := by ring

/-- **THEOREM** (Einstein's equation, exact, the whole tensor with matter, from each frame's own
slice). At a point with curvature `P` (`B.einstein = P.einstein`, any matter), `λ = 3K'`,
`16|K'|ℓ² ≤ 1`: from `SecondOrderCounted P τ`, `ReferenceCounted K' τ`, `BallModularEnergy` and
`Equilibrium` (and the fields of `ExchangeBall`): `G_ab + Λ η_ab = 8πG T_ab` exactly, `G = a/(4ħE)`,
with `|Λ − (3K' + 8πG X)| ≤ (2τ + (6π/5)K'²ℓ⁶)/(4πℓ⁴/15)`. -/
theorem einstein_every_slice (B : ExchangeBall 4 Vx L S ι) (P : PointCurvature 4)
    (hG : B.einstein = P.einstein) {K' τ : ℝ} (hlam : B.referenceCurvature = 3 * K')
    (hK' : 16 * |K'| * B.ℓ ^ 2 ≤ 1) (hS : SecondOrderCounted B P τ)
    (h0 : B.ReferenceCounted K' τ) (hM : B.BallModularEnergy) (hEq : B.Equilibrium) :
    ∃ Λ : ℝ, B.einstein + Λ • minkowskiMatrix 4 = α B • B.stress ∧
      |Λ - (3 * K' + α B * B.X)| ≤
        (2 * τ + 6 * Real.pi / 5 * (K' ^ 2 * B.ℓ ^ 6)) / (4 * Real.pi * B.ℓ ^ 4 / 15) := by
  obtain ⟨Λ, hE, hΛ⟩ := B.einstein_within_links (by norm_num)
    (linkDeficit_of_secondOrder B P hG hlam hK' hS h0) hM hEq
  refine ⟨Λ, hE, ?_⟩
  rw [hlam, areaDeficitCoefficient_four] at hΛ
  exact hΛ

/-! ## Step 4: the Einstein static universe in every rest frame -/

/-- **THEOREM**. The static round slice's point curvature with `k = 1/a²` has the Einstein tensor
the library computes for the Einstein static universe in the static observer's frame. -/
theorem esu_point_einstein {a : ℝ} (ha : a ≠ 0) (p : Vec (3 + 1)) :
    (staticSphere (1 / a ^ 2)).einstein = frameEin 0 (esuV (n := 3) a) p := by
  have hE := frameEin_of_einstein (esu_einstein_three (α := 1) (ρ₀ := 2 / a ^ 2) ha (by ring) p)
  rw [hE, staticSphere_einstein]
  have hT : frameT 0 (esuV (n := 3) a) (esuT a (2 / a ^ 2)) p =
      Matrix.of fun b c : Fin 4 => 2 / a ^ 2 * δ b 0 * δ c 0 := by
    ext b c; rw [esuT, frameT_fluid]; simp
  rw [hT]
  ext b c
  simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul, minkowskiMatrix,
    Matrix.diagonal_apply, one_mul]
  fin_cases b <;> fin_cases c <;> simp [sp, δ] <;> ring

/-- **THEOREM** (the slice of every rest frame in the Einstein static universe).
`R_u = 2 G(u, u) = 6/a² + (4/a²) Σᵢ uᵢ²`. -/
theorem esu_slice (a : ℝ) {u : Fin 4 → ℝ} (hu : IsRestFrame u) :
    sliceScalar (staticSphere (1 / a ^ 2)) u =
      6 / a ^ 2 + 4 / a ^ 2 * (u 1 ^ 2 + u 2 ^ 2 + u 3 ^ 2) := by
  rw [staticSphere_slice _ hu.1]; ring

/-- **THEOREM** (the window in the Einstein static universe). A rest frame's slice is in the window
exactly when `16 (1/a² + (2/(3a²)) Σᵢ uᵢ²) ℓ² ≤ 1`: a bound on the boost. -/
theorem esu_window_iff (a ℓ : ℝ) {u : Fin 4 → ℝ} (hu : IsRestFrame u) :
    16 * |sliceScalar (staticSphere (1 / a ^ 2)) u / 6| * ℓ ^ 2 ≤ 1 ↔
      16 * (1 / a ^ 2 + 2 / (3 * a ^ 2) * (u 1 ^ 2 + u 2 ^ 2 + u 3 ^ 2)) * ℓ ^ 2 ≤ 1 := by
  rw [esu_slice a hu]
  have e : (6 / a ^ 2 + 4 / a ^ 2 * (u 1 ^ 2 + u 2 ^ 2 + u 3 ^ 2)) / 6 =
      1 / a ^ 2 + 2 / (3 * a ^ 2) * (u 1 ^ 2 + u 2 ^ 2 + u 3 ^ 2) := by
    field_simp; ring
  rw [e, abs_of_nonneg (by positivity)]

theorem esu_frameT {a ρ₀ : ℝ} (p : Vec (3 + 1)) :
    frameT 0 (esuV (n := 3) a) (esuT a ρ₀) p = Matrix.of fun b c : Fin 4 => ρ₀ * δ b 0 * δ c 0 := by
  ext b c; rw [esuT, frameT_fluid]; simp

/-- **THEOREM** (AK's mismatch removed). In the Einstein static universe with dust `αρ₀ = 2/a²`,
in **every** rest frame `u` in the window, the sliced frame equation (`frame_equation_sliced`:
the frame's links count its own slice, `R_u = 6/a² + (4/a²) Σᵢ uᵢ²`) reads
`|1/a² − (3K' + αX)| ≤ tol(R_u/6, K', τ, ℓ)/coef`: no constraint on the boost. AK's
`esu_boosted_counts`, which counted the round slice in a boosted frame, forced
`(2/a²) Σᵢ uᵢ² ≤ 2 tol/coef`. -/
theorem esu_sliced_frame (B : ExchangeBall 4 Vx L S ι) {a ρ₀ K' τ : ℝ} (ha : a ≠ 0)
    {p : Vec (3 + 1)} (hρ : α B * ρ₀ = 2 / a ^ 2)
    (hG : B.einstein = frameEin 0 (esuV (n := 3) a) p)
    (hT : B.stress = frameT 0 (esuV (n := 3) a) (esuT a ρ₀) p)
    (hlam : B.referenceCurvature = 3 * K') {u : Fin 4 → ℝ} (hu : IsRestFrame u)
    (hK : 16 * |sliceScalar (staticSphere (1 / a ^ 2)) u / 6| * B.ℓ ^ 2 ≤ 1)
    (hK' : 16 * |K'| * B.ℓ ^ 2 ≤ 1)
    (hc : SliceCountedIn B (sliceScalar (staticSphere (1 / a ^ 2)) u) τ u)
    (h0 : B.ReferenceCounted K' τ)
    (hM : B.deltaK u = areaDeficitCoefficient 4 B.ℓ * (u ⬝ᵥ (B.stress *ᵥ u) + B.X))
    (hEq : B.deltaS_area u + B.deltaS_matter u = 0) :
    |1 / a ^ 2 - (3 * K' + α B * B.X)| ≤
      ExchangeBall.tol (sliceScalar (staticSphere (1 / a ^ 2)) u / 6) K' τ B.ℓ /
        (4 * Real.pi * B.ℓ ^ 4 / 15) := by
  have hG' : B.einstein = (staticSphere (1 / a ^ 2)).einstein := by
    rw [hG, esu_point_einstein ha p]
  have hf := frame_equation_sliced B _ hG' hlam hu hK hK' hc h0 hM hEq
  have hx := (esu_every_frame (α := α B) ha hρ p hu (3 * K') B.X).2.2
  rw [← hG, ← hT] at hx
  have e : u ⬝ᵥ (B.einstein *ᵥ u) - 3 * K' - α B * (u ⬝ᵥ (B.stress *ᵥ u) + B.X) =
      1 / a ^ 2 - (3 * K' + α B * B.X) := hx
  rw [e] at hf
  exact hf

/-- **THEOREM** (the Einstein static universe through the link route in every frame, exact). With
`B.einstein` the library's Einstein tensor of the Einstein static universe of radius `a` and
`B.stress` its dust at rest of density `ρ₀` (free), `λ = 3K'`, `16|K'|ℓ² ≤ 1`: from
`SecondOrderCounted` (each frame's links count its own slice, `R_u = 6/a² + (4/a²)Σᵢuᵢ²`),
`ReferenceCounted`, `BallModularEnergy` and `Equilibrium`: **`αρ₀ = 2/a²`** and Einstein's
equation holds with **`Λ = 1/a²`**, and `|1/a² − (3K' + αX)| ≤ (2τ + (6π/5)K'²ℓ⁶)/(4πℓ⁴/15)`.
The links alone fix the density and the cosmological term separately (AK needed the count ratio's
equation for that, `esu_links_and_counts`). -/
theorem esu_every_slice (B : ExchangeBall 4 Vx L S ι) {a ρ₀ K' τ : ℝ} (ha : a ≠ 0)
    {p : Vec (3 + 1)} (hG : B.einstein = frameEin 0 (esuV (n := 3) a) p)
    (hT : B.stress = frameT 0 (esuV (n := 3) a) (esuT a ρ₀) p)
    (hlam : B.referenceCurvature = 3 * K') (hK' : 16 * |K'| * B.ℓ ^ 2 ≤ 1)
    (hS : SecondOrderCounted B (staticSphere (1 / a ^ 2)) τ) (h0 : B.ReferenceCounted K' τ)
    (hM : B.BallModularEnergy) (hEq : B.Equilibrium) :
    α B * ρ₀ = 2 / a ^ 2 ∧
      B.einstein + (1 / a ^ 2) • minkowskiMatrix 4 = α B • B.stress ∧
      |1 / a ^ 2 - (3 * K' + α B * B.X)| ≤
        (2 * τ + 6 * Real.pi / 5 * (K' ^ 2 * B.ℓ ^ 6)) / (4 * Real.pi * B.ℓ ^ 4 / 15) := by
  have hG' : B.einstein = (staticSphere (1 / a ^ 2)).einstein := by
    rw [hG, esu_point_einstein ha p]
  obtain ⟨Λ, hE, hΛ⟩ := einstein_every_slice B _ hG' hlam hK' hS h0 hM hEq
  have hEin := staticSphere_einstein (1 / a ^ 2)
  rw [hG', hEin, hT, esu_frameT] at hE
  have h11 := congrFun (congrFun hE 1) 1
  have h00 := congrFun (congrFun hE 0) 0
  simp [sp, minkowskiMatrix, δ] at h11 h00
  have hΛv : Λ = 1 / a ^ 2 := by rw [one_div]; linarith
  subst hΛv
  refine ⟨?_, ?_, hΛ⟩
  · rw [div_eq_mul_inv]; rw [one_div] at h00; linarith
  · rw [hG', hEin, hT, esu_frameT]
    exact hE

end

end Unification.RegistrationCore.BoostedDeficit

#print axioms Unification.RegistrationCore.BoostedDeficit.SliceCountedIn
#print axioms Unification.RegistrationCore.BoostedDeficit.slice_deficit_in_frame
#print axioms Unification.RegistrationCore.BoostedDeficit.curvQuad_rest
#print axioms Unification.RegistrationCore.BoostedDeficit.frame_equation_sliced
#print axioms Unification.RegistrationCore.BoostedDeficit.slice_window_bounded_iff
#print axioms Unification.RegistrationCore.BoostedDeficit.probes
#print axioms Unification.RegistrationCore.BoostedDeficit.probes_rest
#print axioms Unification.RegistrationCore.BoostedDeficit.pair_bounds
#print axioms Unification.RegistrationCore.BoostedDeficit.two_bound
#print axioms Unification.RegistrationCore.BoostedDeficit.entries_of_probes
#print axioms Unification.RegistrationCore.BoostedDeficit.einstein_within_window
#print axioms Unification.RegistrationCore.BoostedDeficit.SecondOrderCounted
#print axioms Unification.RegistrationCore.BoostedDeficit.secondOrder_of_sliceCounted
#print axioms Unification.RegistrationCore.BoostedDeficit.linkDeficit_of_secondOrder
#print axioms Unification.RegistrationCore.BoostedDeficit.einstein_every_slice
#print axioms Unification.RegistrationCore.BoostedDeficit.esu_point_einstein
#print axioms Unification.RegistrationCore.BoostedDeficit.esu_slice
#print axioms Unification.RegistrationCore.BoostedDeficit.esu_window_iff
#print axioms Unification.RegistrationCore.BoostedDeficit.esu_frameT
#print axioms Unification.RegistrationCore.BoostedDeficit.esu_sliced_frame
#print axioms Unification.RegistrationCore.BoostedDeficit.esu_every_slice
